"""Exact finite certificate for the arbitrary-zero-residue wheel, generation 27.
Run with Python 3 (not -O) and SymPy. Factor discovery is not trusted."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm, prod
from sympy import factorint
import json

proved={2}
def certify(p):
    if p in proved:return
    fac={int(q):int(e) for q,e in factorint(p-1).items()}
    assert all(1<q<p and e>0 for q,e in fac.items())
    assert prod(q**e for q,e in fac.items())==p-1
    for q in fac:certify(q)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fac):break
    else:raise AssertionError(p)
    proved.add(p)

f=[0,1]
for _ in range(180):f.append(f[-1]+f[-2])
ps=set()
for d in range(1,181):
    g=gcd(f[d],f[d+1]-1)
    fac={int(q):int(e) for q,e in factorint(g).items()}
    assert prod(q**e for q,e in fac.items())==g
    for p in fac:certify(p)
    ps.update(fac)
ps.discard(2)
assert len(ps)==123 and len(proved)==148
F={}
for p in ps:
    a,b=0,1;vals=[]
    for _ in range(180):
        vals.append(a);a,b=b,(a+b)%p
        if (a,b)==(0,1):break
    else:raise AssertionError(p)
    assert len(vals)%2==0
    F[p]=vals

N=10000
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for i in range(p,N+1,p):phi[i]-=phi[i]//p

def data(ms,ww,k):
    mins=[min(phi[P//gcd(P,m)] for P in range(182,N+1,2)) for m in ms]
    assert all(N>=2*m*v*v for m,v in zip(ms,mins))
    tail=sum((Q(2*w,sum(ww)*v) for w,v in zip(ww,mins)),Q(0))
    rows=[]
    for p,v in F.items():
        P=len(v);us=[u for u in range(P) if gcd(u,P)==1]
        assert len(us)==phi[P]
        c=Counter()
        for m,w in zip(ms,ww):
            for u in us:c[v[m*u%P]]+=w
        assert c[0]==0
        weights=sorted([(Q(n,sum(ww)*len(us)),a) for a,n in c.items() if Q(n,sum(ww)*len(us))>tail],reverse=True)
        if weights:rows.append((weights[0][0],p,weights))
    rows.sort(reverse=True)
    D=lcm(tail.denominator,*(w.denominator for _,_,ws in rows for w,_ in ws))
    ds=[(int(w*D),p,[(int(x*D),a) for x,a in ws]) for w,p,ws in rows]
    td=int(D*tail)
    assert all(w>td for w,_,_ in ds)
    return ds,D,td,tail,mins

def verify(ms,ww,k,expected):
    ds,D,td,tail,mins=data(ms,ww,k)
    prefix=[0]
    for w,p,ws in ds:prefix.append(prefix[-1]+w)
    def upper(i,j):
        end=min(i+j,len(ds));return prefix[end]-prefix[i]+(j-end+i)*td
    ncases=maxT=tries=0
    def visit(i,chosen,total):
        nonlocal ncases,maxT,tries
        j=k-len(chosen)
        if total+upper(i,j)<3*D:return
        if total+j*td>=3*D:
            # Verified that no dangerous case includes any anonymous coordinate,
            # including an unlisted prime, low-probability residue or padding.
            assert j==0
            ncases+=1
            T=lcm(6,*(len(F[p]) for p,a in chosen));maxT=max(maxT,T)
            for u in range(1,T):
                if gcd(u,T)!=1:continue
                for m in ms:
                    tries+=1
                    if sum(F[p][m*u%len(F[p])]==a for p,a in chosen)<=2:return
            raise AssertionError(chosen)
        if j==0:return
        for t in range(i,len(ds)):
            w,p,ws=ds[t]
            if total+w+upper(t+1,j-1)<3*D:break
            for x,a in ws:
                if total+x+upper(t+1,j-1)<3*D:break
                visit(t+1,chosen+[(p,a)],total+x)
    visit(0,[],0)
    assert ncases==expected
    return dict(multipliers=ms,weights=ww,k=k,tail=str(tail),totient_minima=mins,heavy_cases=ncases,max_period=maxT,witness_trials=tries,heavy_prime_rows=len(ds),anonymous_cases=0)

if __name__=='__main__':
    results=[verify((3,6),(1,1),9,1536),verify((1,2),(1,4),12,635904)]
    print(json.dumps(dict(prime_inventory=len(ps),certified_primes=len(proved),results=results),indent=2))
