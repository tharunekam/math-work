"""Verify five signed surviving 291–320 reductions and recovered coordinate maps."""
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
    raw=json.loads((worker/'verification/filtered-midpoints-291-320'/str(j)/'maps.json').read_text())
    assert [z[0] for z in raw]==list(range(1,{-304:8,309:4,-309:4,-311:2,317:4}[j]))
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
        for p,k in d['screen']:
            rhs=[h for h in rhs if prior.fixed_rhs(f,g,h,p,p**k,j)]
        for rule in d['primeRestrictions']:
            assert rule['reason']=='root-quotients'
            p=rule['p']; annotated=rule['rows']
            assert roots(f,p)==([int(r[0]) for r in annotated],False)
            eligible=set()
            for off,e,q in annotated:
                vals=coefficients(f,[p,int(off),0,1]); scale=p**e
                assert e>=1 and all(v%scale==0 for v in vals)
                unit=[(v//scale)%p for v in vals]
                assert unit==[int(q),0,0,0,0] and unit[0]
                residues={unit[0]*pow(x,4,p)%p for x in range(1,p)}
                for h in rhs:
                    if h%scale==0 and (h//scale)%p in residues: eligible.add(h)
            rhs=[h for h in rhs if h%p or h in eligible]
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
            tests=d['unitLocal'].get(str(h))
            if tests:
                p,k=tests; m=p**k
                assert p in (2,19) and (p!=2 or RD%2)
                powers={pow(a,4,m) for a in range(m) if a%p}
                a,b,c,dd=matrix
                for s,t in prior.normalized_charts(p,m):
                    if not ((a*s+b*t)%p or (c*s+dd*t)%p): continue
                    if prior.evaluate(U,s,t)%m not in powers: continue
                    if p==2:
                        rv=sum(v*s**q*t**(6-q) for q,v in enumerate(R))
                        if prior.evaluate(Z,s,t)%2==0 or rv%2!=(1+j)%2: continue
                    raise AssertionError(('local witness',j,i,h,p,k,s,t))
        print(f'{j:+d}, class {i}: surviving unit RHS {sorted(h for h in rhs if str(h) not in d["unitLocal"])}')
    print(f'{j:+d}: verified all {len(models)} nonidentity classes')

if __name__=='__main__':
    for j in [-304,-309,309,-311,317]:
        verify(j)
