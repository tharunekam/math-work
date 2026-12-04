"""Independent Kummer-image and projected-squareclass recomputation; bounded CF controls."""
from pathlib import Path
from fractions import Fraction
from math import isqrt,gcd,prod
from functools import lru_cache
import itertools,json,hashlib,sys
import sympy as sp

here=Path(__file__).resolve().parent
src=here.parent/'pell-specializations'
mods=(16,9,25,49,11,13,17,19,23,29,31,37,41,43)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def filej(path):return json.loads(path.read_text())
@lru_cache(None)
def prime(p):
    if p in (2,3):return True
    assert p>3 and p%2
    # Complete Lucas/Pocklington criterion using a proven full factorization of p-1.
    fm={int(q):int(e) for q,e in sp.factorint(p-1).items()}
    assert prod(q**e for q,e in fm.items())==p-1 and all(prime(q) for q in fm)
    for q in fm:
        a=next((a for a in range(2,200) if pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1),None)
        assert a is not None,(p,q)
    return True
def lift_group(gens):
    S={0}
    for g in gens:S.update(v^g for v in list(S))
    return S
def local(x,p):
    x=Fraction(x);assert x
    if p==-1:return int(x<0)
    a=x.numerator;b=x.denominator;parity=0
    while a%p==0:a//=p;parity^=1
    while b%p==0:b//=p;parity^=1
    if p==2:
        u=(a*pow(b,-1,8))%8
        # Independent squareclass basis -1,5,2; this differs from the generating code.
        return parity*4 + {1:0,7:1,5:2,3:3}[u]
    l=pow((a*pow(b,-1,p))%p,(p-1)//2,p);assert l in [1,p-1]
    return (2 if parity else 0)+int(l==p-1)
def restrict(basis,eq):
    i=next((i for i,u in enumerate(basis) if (u&eq).bit_count()%2),None)
    if i is None:return basis
    pivot=basis[i]
    return [u^pivot if (u&eq).bit_count()%2 else u for j,u in enumerate(basis) if j!=i]
def check_recorded_prime(cert):
    n=cert['n'];prime(n)
    if cert['method']=='deterministic-64bit':assert n<2**64;return
    assert cert['method']=='Pocklington'
    seen=set();F=1
    for row in cert['factors']:
        p,e,a=row['p'],row['e'],row['a']
        assert p not in seen and e>0 and row['prime_certificate']['n']==p
        check_recorded_prime(row['prime_certificate'])
        assert pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//p,n)-1,n)==1
        F*=p**e;seen.add(p)
    assert F==cert['F'] and (n-1)%F==0 and F*F>n

def verify_bound_and_controls(r,rec):
    t,s=r['t'],r['s'];assert s*s==33*t*t+46*t+17 and (21*t+13-3*s)%2==0
    five={t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,
          (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)}
    assert len(five)==5 and int(rec['upper_bound'])==max(10**120,max(five))
    assert set(rec['all_x'])==five
def permitted_places(r):
    b,c=r['b'],r['c']; fs=r['fully_factored'];t=r['t']
    ns={'t1':t+1,'t3':3*t+1,'t4':4*t+1,'b':b,'L':b-1}
    assert b==12*t+7 and c==12*t*t+19*t+8 and c-1==b*(t+1) and c-b==(3*t+1)*(4*t+1)
    assert set(fs)==set(ns)
    for key,ff in fs.items():
        assert prod(int(p)**e for p,e in ff.items())==ns[key] and all(prime(int(p)) for p in ff)
    ps=sorted({int(p) for ff in fs.values() for p in ff})
    recs=r.get('large_prime_certificates',{})
    for z,cert in recs.items():assert cert['n']==int(z);check_recorded_prime(cert)
    assert set(map(int,recs))=={p for p in {*ps,*r['certified_c_divisors']} if p>=2**64}
    assert all(c%p==0 and prime(p) for p in r['certified_c_divisors'])
    return ps
def project(r):
    ps=permitted_places(r);b,c=r['b'],r['c'];es=(-b,-c,-b*c)
    actual=[];raw=[]
    for p in ps:
        m=[]
        if (b-1)%p==0:m.append(2)
        if (c-1)%p==0:m.append(1)
        if (c-b)%p==0 and c%p:m.append(3)
        group={0}
        for v in m:
            if v not in group:actual.append((p,v));group=lift_group([*group,v])
        if any(v&1 for v in m):raw.append(p)
    assert raw==r['k_support'] and len(raw)==r['raw_k_count'].bit_length()-1
    n=len(actual);basis=[1<<j for j in range(n)];pcnt=0;checks=0
    for cert in r['local_certificates']:
        p=cert['p'];assert prime(p);bits=3 if p==2 else 2;gens=[]
        for item in cert['points']:
            X=Fraction(item['x']);T=[X-z for z in es]
            if 0 in T:
                i=T.index(0);T[i]=prod(q for j,q in enumerate(T) if j!=i)
            w=[local(q,p) for q in T];assert w[0]^w[1]^w[2]==0
            if item['kind']=='known rational point':
                y2=prod(X-z for z in es);assert y2>=0 and isqrt(y2.numerator)**2==y2.numerator and isqrt(y2.denominator)**2==y2.denominator
            gens.append(w[0]+(w[1]<<bits));checks+=1
        group=lift_group(gens);assert len(group)==(8 if p==2 else 4)
        cols=[((local(u,p) if v&1 else 0)+((local(u,p) if v&2 else 0)<<bits)) for u,v in actual]
        for mask in range(1,1<<(2*bits)):
            if all((q&mask).bit_count()%2==0 for q in group):
                eq=sum(1<<i for i,q in enumerate(cols) if (q&mask).bit_count()%2)
                basis=restrict(basis,eq)
        pcnt+=1
    assert len(basis)==r['integral_pair_space_dim']
    def image(e):
        h=0
        for j,(p,m) in enumerate(actual):
            if e>>j&1 and m&1:h^=1<<ps.index(p)
        return h
    ks=sorted(prod(p for i,p in enumerate(ps) if v>>i&1) for v in lift_group(map(image,basis)))
    assert ks==r['squareclasses'] and len(ks)==1<<r['projected_k_dim']
    return dict(places=pcnt,local_point_witnesses=checks,raw=r['raw_k_count'],possible=len(ks),pair_dimension=len(basis))
@lru_cache(None)
def local_ok(b,c,k,m):
    sq={k*y*y%m for y in range(m)}
    return any((c*x+1)%m in sq and (x+1)*(b*x+1)%m in sq for x in range(m))
def ns(D,F):
    if isqrt(D)**2==D:return 0
    a=1
    for p,e in F.items():
        if D%p==0:assert D%(p*p)!=0;continue
        if p==2:a*=1+2*int(D%4==1)+4*(e-1)*int(D%8==1)
        elif pow(D,(p-1)//2,p)==1:a*=1+2*e
    return a
def audit_cf(r,rec):
    b,c,t=r['b'],r['c'],r['t'];F={int(p):e for p,e in r['fully_factored']['L'].items()}
    ks=[k for k in r['squareclasses'] if all(local_ok(b%m,c%m,k%m,m) for m in mods)]
    total=sum(ns(b*k,F) for k in ks)
    assert total==rec['convergent_streams'] and len(ks)==rec['after_local']
    ret={'status':rec['status'],'independent_stream_count':total,'classes_after_local':len(ks)}
    if rec['status']=='stream_budget_skip':
        assert total>rec['budget'];return ret
    assert rec['status']=='complete' and [z[0] for z in rec['classes']]==ks
    xs={x for k,s,steps,num,ans in rec['classes'] for x in ans}
    assert xs==set(rec['all_x'])
    for k,s,steps,num,ans in rec['classes']:
        assert ns(b*k,F)==s
        for x in ans:
            n=c*x+1;assert n%k==0 and isqrt(n//k)**2==n//k
    for x,y in zip(rec['all_x'],rec['square_roots'],strict=True):
        assert 0<x<=int(rec['upper_bound']) and int(y)**2==(x+1)*(b*x+1)*(c*x+1)
    verify_bound_and_controls(r,rec)
    ret['bound']=rec['upper_bound'];ret['witnesses']=len(xs);return ret
def first_four(r,sel,rec):
    b,c=r['b'],r['c']; ps=sel['candidate_primes'];w=len(ps);es=(-b,-c,-b*c)
    assert ps[0]==-1 and all(prime(p) for p in ps[1:])
    for e in es:
        for f in es:
            if e<=f:continue
            n=e-f
            for p in ps[1:]:
                while n%p==0:n//=p
            assert n==1
    basis=[1<<i for i in range(2*w)]
    for loc in sel['local_images']:
        p=loc['place'];width=loc['width'];g=[]
        for item in loc['image_basis']:
            X=Fraction(item['x']);T=[X-e for e in es]
            if 0 in T:
                i=T.index(0);T[i]=prod(y for j,y in enumerate(T) if j!=i)
            a,z,t=[local(y,p) for y in T];assert a^z^t==0;g.append(a+(z<<width))
        im=lift_group(g);assert len(im)==(2 if p==-1 else 8 if p==2 else 4)
        cols=[local(q,p) for q in ps]+[local(q,p)<<width for q in ps]
        for mask in range(1,1<<(2*width)):
            if all((v&mask).bit_count()%2==0 for v in im):
                basis=restrict(basis,sum(1<<i for i,v in enumerate(cols) if (v&mask).bit_count()%2))
    assert len(basis)==sel['global_selmer_dimension']
    def sf(x):
        s=-1 if x<0 else 1;x=abs(x)
        for p in ps[1:]:
            while x%p==0:
                x//=p
                if s%p==0:s//=p
                else:s*=p
        assert x==1
        return s
    ks=set()
    for v in lift_group(basis):
        dx,dy=[prod(p for i,p in enumerate(ps) if v>>(l*w+i)&1) for l in range(2)]
        dc,db=sf(dx*b),sf(dy*c);d1=sf(dc*db)
        if min(d1,db,dc)<=0:continue
        if all(q%d==0 and gcd(a,d)==1 for q,a,d in (( (b-1)*(c-1),1,d1),((b-1)*(b-c),b,db),((c-1)*(c-b),c,dc))):ks.add(dc)
    assert sorted(ks)==sel['singled_squareclasses']
    ks=[k for k in sorted(ks) if all(local_ok(b%m,c%m,k%m,m) for m in mods)]
    assert ks==[row[0] for row in rec['classes']]
    xs={x for k,method,count,ans in rec['classes'] for x in ans}
    assert xs==set(rec['all_x'])
    for x,y in zip(rec['all_x'],rec['square_roots'],strict=True):
        assert 0<x<=int(rec['upper_bound']) and int(y)**2==(x+1)*(b*x+1)*(c*x+1)
    verify_bound_and_controls(r,rec)
    return dict(dimension=len(basis),classes_after_local=len(ks),witnesses=len(xs),bound=rec['upper_bound'])
def run():
    rs={}
    for p in sorted(src.glob('projection-*.json')):
        r=filej(p)
        if r['status']!='projected':rs[str(r['t'])]={'status':r['status'],'receipt':sha(p)};continue
        a=project(r);a.update(t=r['t'],index=r['index'],receipt=sha(p))
        q=src/f'cf-{r["t"]}.json'
        if q.exists():a.update(cf=audit_cf(r,filej(q)),cf_receipt=sha(q))
        for label in ('native','complete'):
            m=src/f'{label}-{r["t"]}.json'
            if not m.exists():continue
            if label=='native':v=audit_cf(r,filej(m))
            else:
                s=src/f'selmer-{r["t"]}.json'
                v=first_four(r,filej(s),filej(m));v['selmer_sha256']=sha(s)
            a[label]=v;a[label+'_receipt']=sha(m)
        rs[str(r['t'])]=a
    print('audited',len(rs),'projection rows, prime proofs',prime.cache_info().currsize,flush=True)
    return rs
if __name__=='__main__':
    d=run()
    full={'sources':{str(n.relative_to(src.parent)):sha(n) for n in [src/'projected.py',src/'fast_residue.py',src/'primality.py',src/'native_driver.py',src/'stream_cf.cpp',src/'scan.py',src.parent/'last-five-curve'/'local_descent.py',src.parent/'elliptic-search'/'cf_partial.py']},'prime_certificates_reconstructed':prime.cache_info().currsize,'rows':d}
    (here/'projection-replay.json').write_text(json.dumps(full,indent=2)+'\n')
