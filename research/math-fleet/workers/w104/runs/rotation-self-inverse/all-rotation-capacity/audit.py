"""Exact W104/W23 all-rotation capacity audit. Requires sympy and networkx.
python audit.py 19
Optional archived open rows: python audit.py archive COVERAGE.json PRIMES.json
Use the existing 97..127 checkpoint and its prime certificates.
"""
from math import gcd
from functools import lru_cache
from collections import Counter
import json,sys
import networkx as nx
from sympy import factorint,divisors
@lru_cache(None)
def data(n):
    M=(1<<n)-1
    if n>=97:
        primes=list(map(int,json.load(open(sys.argv[3])))); fac={}; rem=M
        for p in primes:
            if p<2: continue
            a=0
            while rem%p==0: rem//=p;a+=1
            if a:fac[p]=a
        assert rem==1
        ds=[1]
        for p,a in fac.items():ds=[v*p**i for v in ds for i in range(a+1)]
        ds.sort()
    else:
        fac={int(p):int(a) for p,a in factorint(M).items()}; ds=list(map(int,divisors(M)))
    ks=list(map(int,divisors(n)))
    phi={e:e for e in ds}
    for p in fac:
        for e in ds:
            if e%p==0:phi[e]=phi[e]//p*(p-1)
    per={e:next(k for k in ks if ((1<<k)-1)%e==0) for e in ds}
    iper={e:next(k for k in ks if ((1<<k)-1)%e==0 or ((1<<k)+1)%e==0) for e in ds}
    return M,ds,phi,per,iper,ks

def profile(n,d):
    M,*_=data(n)
    return tuple(sorted(set((gcd(d-(1<<j),M),gcd(d+(1<<j),M)) for j in range(n))))

def transport(n,ab):
    M,ds,phi,per,iper,ks=data(n)
    sources=Counter({(1,1):1})
    for e in ds[1:]:
        L=M
        for a,b in ab:
            if a%e==0 or b%e==0:L=gcd(L,M//a)
        p=iper[e];L=gcd(L,(1<<p)-1)
        sources[p,L]+=phi[e]//2
    g=nx.DiGraph();g.add_node('s');g.add_node('t')
    total=(M+1)//2
    assert sum(sources.values())==total
    for f in ds:g.add_edge(('t',f),'t',capacity=2*phi[f])
    for (p,L),mass in sources.items():
        s=('s',p,L);g.add_edge('s',s,capacity=mass)
        for f in ds:
            if L%f==0 and p in (per[f],2*per[f]):g.add_edge(s,('t',f),capacity=total+1)
    val,_=nx.maximum_flow(g,'s','t')
    return val==total,val,total

def old(n,ab):
    M,ds,phi,per,iper,ks=data(n)
    for A,B in ab:
        S={};T={};E={}
        for k in ks:
            a=gcd(A,(1<<k)-1);b=gcd(B,(1<<k)-1)
            if a*(a+b)>4*((1<<k)-1):return False
            F=(a+gcd(A,(1<<k)+1)+b+gcd(B,(1<<k)+1)-2)//2
            G=gcd(M//A,(1<<k)-1)
            S[k]=(F-sum(j*S[j] for j in S if k%j==0))//k
            T[k]=(G-sum(j*T[j] for j in T if k%j==0))//k
            R=S[k]-min(S[k],E.get(k//2,0) if k%2==0 else 0)
            if R>2*T[k]:return False
            E[k]=T[k]-(R+1)//2
    return True

def run(nmax):
    for n in range(2,nmax+1):
        M,*_=data(n);seen=set();counts=Counter();example=None
        for d in range(1,M):
            if d in seen or gcd(d,M)!=1:continue
            orbit={d*(1<<j)%M for j in range(n)};seen.update(orbit)
            counts['orbits']+=1
            ab=profile(n,d)
            if not old(n,ab):counts['prior_reject']+=1;continue
            ok,val,total=transport(n,ab)
            if not ok:counts['new_reject']+=1;example=example or (d,ab,val,total)
        print(n,dict(counts),'example',example,flush=True)

def archived():
    rows=json.load(open(sys.argv[2]));ct=Counter();out=[]
    for r in rows:
        if r['reason']!='open':continue
        n=r['n'];d=int(r['d']);ab=profile(n,d);ct['open']+=1
        if not old(n,ab):ct['prior_reject']+=1;out.append((n,r['A'],'prior'));continue
        ok,val,total=transport(n,ab)
        if not ok:ct['new_reject']+=1;out.append((n,r['A'],val,total))
    print('archive',dict(ct),out,flush=True)

if __name__=='__main__':
    if sys.argv[1]=='archive':archived()
    else:run(int(sys.argv[1]))
