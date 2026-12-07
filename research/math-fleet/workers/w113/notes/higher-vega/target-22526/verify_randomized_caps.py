"""Check each actual integer half and all homogeneous quadratic coefficients on the entire clipped polytope."""
import base64, hashlib, json, subprocess, sys, tempfile, zlib
from fractions import Fraction as F
from pathlib import Path
import numpy as np
HERE=Path(__file__).resolve().parent
from verify_lower_independence_slabs import clipped_generators
from verify_deficient_cover import read,PINS

def verify(packet,work,binary):
    flag=packet['flag']; cap=F(packet['cap']); origin=read(f'sharp-joins-{flag}.json',PINS[flag])
    sources=json.loads((HERE/'signed-price-squares.json').read_bytes())
    old=next(r for r in sources if r['flag']==flag); assert old['cap']==packet['source_cap']
    oldProof=next(r for r in json.loads((HERE/'signed-price-squares-replay.json').read_bytes()) if r['flag']==flag)
    oldCap=F(old['cap']);baseline,_=clipped_generators(origin,oldCap.numerator,oldCap.denominator)
    assert hashlib.sha256(json.dumps(baseline,separators=(',',':')).encode()).hexdigest()==oldProof['generator_sha256']
    vertices,nb=clipped_generators(origin,cap.numerator,cap.denominator)
    V=np.array(vertices,np.int64);S=V.sum(axis=1);N=len(S);assert N==packet['rays']
    A=np.array([[m>>i&1 for i in range(12)]for m in nb],np.int64)
    unpack=lambda data,dtype:np.frombuffer(zlib.decompress(base64.b64decode(data,validate=True)),dtype=dtype)
    old_ids=unpack(packet['old_indices_uint16le'],'<u2');assert len(old_ids)==N and max(old_ids)<len(baseline)
    scales=unpack(packet['positive_scales'],'<u4');assert len(scales)==N and scales.min()>0
    def fill(order):
        assert sorted(order)==list(range(12))
        c=2*V[:,order];rem=S[:,None]-c.cumsum(axis=1)+c
        return np.maximum(0,np.minimum(c,rem))[:,np.argsort(order)]
    ys=[];zs=[];lottery=old['lottery'];T=sum(r[0]for r in lottery)
    assert len(packet['old_price_choices_bits'])==len(lottery)
    policy_changes={}
    for i,k,code in packet.get('custom_half_codes',[]):
        assert type(i) is type(k) is type(code) is int and 0<=i<N and 0<=k<len(lottery) and 0<=code<13*4096 and (i,k) not in policy_changes
        policy_changes[(i,k)]=code
    for k,((w,o,b,_),encoded) in enumerate(zip(lottery,packet['old_price_choices_bits'])):
        assert type(w) is int and w>0
        bits=unpack(encoded,'u1');assert len(bits)==(N+7)//8
        bit=np.unpackbits(bits,bitorder='little');assert not bit[N:].any()
        y=np.where(bit[:N,None],fill(b),fill(o))
        for (i,l),code in policy_changes.items():
            if l!=k:continue
            mask,pivot=divmod(code,13);assert not (mask>>pivot)&1
            y[i]=2*V[i]*((mask>>np.arange(12))&1)
            if pivot<12:y[i,pivot]=S[i]-y[i].sum()
        assert np.array_equal(y.sum(axis=1),S) and np.all((y>=0)&(y<=2*V))
        ys.append(y);zs.append(w*(y@A))
    f=np.column_stack([unpack(s,'i1')[old_ids].astype(np.int64)*1000 for w,s in old['signed_squares']])
    c=[w for w,s in old['signed_squares']];assert all(type(w) is int and w>0 for w in c)
    used=set()
    for i,v in packet.get('field_overrides',[]):
        assert type(i) is int and 0<=i<N and i not in used and len(v)==len(c) and all(type(z) is int and abs(z)<2**31 for z in v)
        f[i]=v;used.add(i)
    marginDen=10**6;D=int(old['square_denominator']);mx=int(S.max())
    assert 0<mx<2**31 and T*mx*mx<2**63 # every nonnegative physical partial dot sum fits
    fieldbound=sum(w*int(np.max(abs(f[:,j])))**2 for j,w in enumerate(c))
    assert fieldbound<2**63
    q=D*127**2*10**6
    assert (29*T*mx*mx*q+4*T*mx*mx*fieldbound)<2**126
    path=work/'numeric.bin'
    with path.open('wb') as out:
        for x,ty in (([N,len(lottery),len(c),T,D,marginDen],'<i8'),(S,'<i8'),(np.column_stack(ys),'<i4'),(np.column_stack(zs),'<i8'),(f,'<i4'),(f*np.array(c)[None,:],'<i8')):
            np.asarray(x,dtype=ty,order='C').tofile(out)
    assert sys.byteorder=='little'; rows=subprocess.check_output([str(binary),str(path)]).splitlines()
    residual=[None]*N; negative=[]; margin=F(1,marginDen)
    mixed={}
    for policy in packet.get('fractional_half_codes',[]):
        i=policy['i'];D0=policy['den'];rr=policy['rows'];assert type(i)is int and 0<=i<N and i not in mixed
        assert type(D0)is int and D0>0 and len(rr)==len(lottery)
        means=[];self_cost=0
        for k,(term,dist) in enumerate(zip(lottery,rr)):
            w=term[0];ybar=np.zeros(12,np.int64);mass=0;seen_codes=set()
            for code,n in dist:
                assert type(code)is type(n)is int and n>0 and code not in seen_codes
                seen_codes.add(code);mask,j=divmod(code,13);assert 0<=mask<4096 and not (mask>>j)&1
                y=2*V[i]*((mask>>np.arange(12))&1)
                if j<12:y[j]=S[i]-y.sum()
                assert np.all((y>=0)&(y<=2*V[i]))and int(y.sum())==int(S[i])
                assert D0*int(S[i])<2**63 and n<=D0
                mass+=n;ybar+=n*y;self_cost+=w*n*int(y@A@y)
            assert mass==D0;means.append(ybar)
        mixed[i]=(D0,means,self_cost)
    for row in rows:
        i,j,a,d=map(int,row.split());gap=F(a,d)-margin
        if i in mixed or j in mixed:continue
        if i==j:assert residual[i] is None;residual[i]=gap
        else:assert i>j and gap<=0;negative.append((i,j,gap))
    for i,(di,means,self_cost)in mixed.items():
        si=int(S[i]);assert T*di*si*mx<2**63
        cross=sum(w*(ys[k]@(A@means[k]))for k,(w,*_)in enumerate(lottery))
        field_product=f@(f[i]*np.array(c))
        for j in range(N):
            if j in mixed and j<i:continue
            sj=int(S[j])
            if i==j:expect=F(25*self_cost,4*T*di*si*si)
            elif j in mixed:
                dj,mu2,_=mixed[j];g=sum(w*sum(int(a)*int(b)for a,b in zip(means[k],A@mu2[k]))for k,(w,*_)in enumerate(lottery))
                expect=F(25*g,4*T*di*dj*si*sj)
            else:expect=F(25*int(cross[j]),4*T*di*si*sj)
            gap=1-expect-F(int(field_product[j]),q)-margin
            if i==j:residual[i]=gap
            elif gap<=0:negative.append((i,j,gap))
    assert all(g is not None for g in residual)
    for i,j,g in negative:
        residual[i]+=g*int(scales[j])/int(scales[i]);residual[j]+=g*int(scales[i])/int(scales[j])
    assert min(residual)>0
    return {'flag':flag,'cap':str(cap),'original_source_sha256':PINS[flag],'geometric_generators':N,
      'physical_half_assignments':N*len(lottery),'exact_mixed_tests':N*(N+1)//2,
      'original_signed_squares':len(c),'changed_field_rows':len(used),'absorbed_pairs_after_fixed_margin':len(negative),
      'minimum_diagonal_residual':str(min(residual)),'unordered_energy_upper':str((1-margin)/50),
      **({'conditionally_randomized_generators':len(mixed),'conditional_endpoint_terms':sum(len(v)for a in packet['fractional_half_codes']for v in a['rows'])}if mixed else {}),
      **({'custom_half_codes':len(policy_changes)} if policy_changes else {})}

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);binary=work/'cap_integer'
        subprocess.run(['c++','-O3','-march=native','-std=c++17',str(HERE/'cap_integer.cpp'),'-o',str(binary)],check=True)
        data=json.loads(Path(sys.argv[1]).read_bytes())
        print(json.dumps([verify(r,work,binary) for r in (data if isinstance(data,list)else [data])],indent=2))
