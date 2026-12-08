from replay import block, mul, norm, conj, prod, divide
from itertools import product, combinations
from collections import Counter
from math import gcd
import json

def experiment(variable,u):
    blocks=[block(lo,10) for lo in (101,1009,10009,100003,1000009)]
    factors=sum(blocks,[]); primes=[p for p,_ in factors]
    q=1
    for p in primes:q*=p
    words=[tuple((a+b*j)%5 for j in range(5)) for a,b in product(range(5),repeat=2)]
    supports=[tuple(10*j+2*c+r for j,c in enumerate(w) for r in (0,1)) for w in words]
    d=min(len(set(s)-set(t)) for s,t in combinations(supports,2));t=10
    def points(color):
        out=[]
        for wi,s in enumerate(supports):
            for v in range(4 if variable else 1):
                if variable: sig=tuple(((v>>(j%2))&1)^((wi+j//2+color*(j%3==0))%2) for j in range(t))
                else: sig=(color,)*t
                den=prod(conj(factors[i][1]) if bit==0 else factors[i][1] for i,bit in zip(s,sig))
                coord=divide((u*q,0) if color==0 else (0,q),den)
                out.append((dict(zip(s,sig)),coord,den))
        return out
    A,B=points(0),points(1);m,n=len(A),len(B);assert len({p for _,p,_ in A+B})==m+n
    D=set();gg=0;outside=0;shared=0;bad=0;maxgood=0;badboth=0;pairgood={};hist=Counter();bothhist=Counter()
    for s,a,da in A:
        good=Counter()
        for v,b,db in B:
            L=norm((a[0]-b[0],a[1]-b[1]));D.add(L);gg=gcd(gg,L)
            assert L==norm(a)+norm(b)-2*(a[0]*b[0]+a[1]*b[1])
            inter=s.keys()&v.keys(); same={p for p in inter if s[p]==v[p]}; opp=inter-same
            assert all(L%primes[p]==0 for p in same) and all(L%primes[p] for p in opp)
            e0=sum(L%(primes[p]**2)==0 for p in v.keys()-s.keys())
            e=e0+len(same);outside+=e0;shared+=len(same);hist[e]+=1
            observed={p for p in s if L%primes[p]} | {p for p in range(50) if p not in s and L%primes[p]**2}
            assert observed<=v.keys() and len(observed)+e==t
            if e>=d:bad+=1
            else:good[L]+=1
            if not variable:
                I={p for p in range(50) if L%primes[p]};J={p for p in range(50) if L%primes[p]**2}
                eb=2*t-len(I)-len(J);bothhist[eb]+=1
                assert I==inter and J<=(s.keys()|v.keys())
                if eb>=2*d-t:badboth+=1
                else:
                    pairgood.setdefault(L,set()).add(tuple(sorted((tuple(sorted(s)),tuple(sorted(v))))))
                    assert len(pairgood[L])==1
        assert max(good.values(),default=0)<=2
        maxgood=max(maxgood,sum(good.values()))
    assert 2*len(D)*m>=m*n-bad and bad*d<=shared+outside
    if not variable:assert 2*len(D)>=m*n-badboth
    assert all(gg%p for p in primes) if not variable else True
    return dict(variable=variable,scale=u,n=n,t=t,d=d,pairs=m*n,palette=len(D),gcd=gg,shared_same_orientation=shared,outside_erasures=outside,bad=bad,max_good_pin=maxgood,hist=dict(hist),two_sided_bad=None if variable else badboth,two_sided_hist=None if variable else dict(bothhist),primes=primes)

if __name__=='__main__':
    print(json.dumps([experiment(v,u) for v,u in product((False,True),(1,3,5,7))],indent=2))
