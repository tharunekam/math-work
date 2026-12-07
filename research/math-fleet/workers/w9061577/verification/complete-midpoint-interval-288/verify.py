"""Verify signed 274, -277, -278 and 288 reductions and recovered coordinate maps."""
from pathlib import Path
from functools import cache
import importlib.util
import math
import json

folder=Path(__file__).resolve().parent
worker=folder.parent.parent.parent
data=json.loads((folder/'certificate.json').read_text())
spec=importlib.util.spec_from_file_location('prior_cover_replay',folder.parent/'frontier269/verify.py')
prior=importlib.util.module_from_spec(spec)
spec.loader.exec_module(prior)
coefficients=prior.coefficients
roots=prior.roots

@cache
def prime(n):
    if n<1000: return prior.prime(n)
    c=data['primality'][str(n)]
    fs=[(int(q),e) for q,e in c['factors']]
    if not all(1<q<n and prime(q) and e>0 for q,e in fs): return False
    a=int(c['witness'])
    return (math.prod(q**e for q,e in fs)==n-1 and pow(a,n-1,n)==1 and
            all(math.gcd(pow(a,(n-1)//q,n)-1,n)==1 for q,e in fs))

def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for k,y in enumerate(b): out[i+k]+=x*y
    return out

def matprod(a,b):
    x,y,z,w=a; r,s,t,u=b
    return [x*r+y*t,x*s+y*u,z*r+w*t,z*s+w*u]

def verify(j):
    row=data['fibers'][str(j)]
    raw=json.loads((worker/'verification/midpoint-extension'/str(j)/'maps.json').read_text())
    assert [z[0] for z in raw]==list(range(1,{274:2,-277:4,-278:2,288:8}[j]))
    models={}
    for (i,f0,g0,b0),z in zip(raw,row['models'],strict=True):
        assert z['id']==i and z['B']=='1'
        f,g=[list(map(int,z[k])) for k in ('F','G')]
        m=list(map(int,z['M'])); q=int(z['square'])
        assert m[0]*m[3]!=m[1]*m[2] and q>0 and math.isqrt(q)**2==q
        assert coefficients(f0,m)==[q*a for a in f]
        assert coefficients(g0,m)==[q*b0*a for a in g]
        models[i]=f,g
    chars=[]
    for z in row['characters']:
        p,t=z['p'],z['z']; A=-(6*j)**2; B=(6*j)**3*(210768-2*j**3+2*j)
        assert prime(p) and (t**3+A*t+B)%p==0 and (3*t*t+A)%p
        vals=[(g[4]-t*f[4])%p for f,g in models.values()]
        bits=[int(pow(v,(p-1)//2,p)==p-1) for v in vals]
        assert 0 not in vals and vals==z['vals'] and bits==z['c']
        chars.append(bits)
    assert len(set(zip(*chars))|{(0,)*len(chars)})==len(models)+1


    for z in row['models']:
        i=z['id']; f,g=models[i]
        if z['modulus'] is not None:
            m=z['modulus']; p=next(k for k in (2,3,5,7,11,13,17,19) if m%k==0)
            assert not prior.square_chart(f,g,p,m,j)
            continue
        d=row['cases'][str(i)]
        b=math.lcm(prior.bezout(f,g),prior.bezout(f[::-1],g[::-1]))
        fs=[(int(p),e) for p,e in d['factors']]
        assert int(d['bound'])==b==math.prod(p**e for p,e in fs)
        assert all(prime(p) for p,e in fs)
        rhs=[1]
        for p,e in fs: rhs=[h*p**(2*k) for h in rhs for k in range(e//2+1)]
        moduli=[(2,256),(3,27),(5,25)]
        if 'primeRestriction' in d: moduli.append((int(d['primeRestriction']['p']),)*2)
        for p,m in moduli: rhs=[h for h in rhs if prior.fixed_rhs(f,g,h,p,m,j)]
        if 'primeRestriction' in d:
            r=d['primeRestriction']; p=int(r['p'])
            assert r['content']==0 and len(r['detail'])==1
            detail=r['detail'][0]; off=int(detail['offset'])
            assert roots(f,p)==([off],False)
            vals=coefficients(f,[p,off,0,1]); assert all(v%(p*p)==0 for v in vals)
            unit=[(v//(p*p))%p for v in vals]
            assert detail['e']==2 and unit==list(map(int,detail['u']))
            assert unit[0] and unit[1:]==[0]*4
            fourth={unit[0]*pow(x,4,p)%p for x in range(1,p)}
            rhs=[h for h in rhs if h%p or (h%(p*p)==0 and (h//(p*p))%p in fourth)]
        assert sorted(rhs)==sorted(map(int,d['unitCases']))
        for h in rhs:
            forms=d['unitCases'][str(h)]; assert len(forms)==1
            r=forms[0]; cur=f; target=h; matrix=[1,0,0,1]
            for rev,ot,pt,dt in r['ops']:
                off,p,div=map(int,(ot,pt,dt))
                content=math.gcd(target,math.gcd(*cur))
                cur=[v//content for v in cur]; target//=content
                assert target%p==0 and roots(cur,p)==(([],True) if rev else ([off],False))
                if rev: assert off==0
                m=[0,1,p,0] if rev else [p,off,0,1]
                matrix=matprod(matrix,m); cur=coefficients(cur,m)
                assert target%div==0 and all(v%div==0 for v in cur)
                target//=div; cur=[v//div for v in cur]
            assert target==1 and cur==list(map(int,r['F'])) and matrix==list(map(int,r['M']))
            m=list(map(int,r['change'])); assert abs(m[0]*m[3]-m[1]*m[2])==1
            U=list(map(int,r['reduced'])); assert coefficients(cur,m)==U
            q=r['coords']; matrix=matprod(matrix,m); T=6*j
            assert matrix==list(map(int,q['totalMatrix']))
            assert coefficients(f,matrix)==[h*v for v in U]
            Z=list(map(int,q['Z'])); D=int(q['D'])
            assert D==1 and coefficients(g,matrix)==[-T*h*v for v in Z]
            R=list(map(int,q['R'])); RD=int(q['RD'])
            t0=210768-2*j**3+2*j; uu=mul(U,U)
            lhs=[T*v for v in mul(R,R)]
            rhs12=[RD**2*(t0*a+b-c) for a,b,c in zip(mul(uu,U),mul(uu,Z),mul(mul(Z,Z),Z))]
            assert lhs==rhs12
        print(f'{j:+d}, class {i}: necessary unit RHS {sorted(rhs)}, all coordinate maps exact')
    print(f'{j:+d}: verified all {len(models)} nonidentity classes')

for j in [274,-277,-278,288]:
    verify(j)
