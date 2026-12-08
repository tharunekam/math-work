from replay import block, mul, norm, conj, prod, divide
from itertools import product, combinations
from collections import Counter
from math import gcd, lcm
import json

def experiment(k, ts, u):
    # 5-ary affine code: one label per block, disjoint chunks of t_j primes.
    blocks=[block(lo,5*t) for lo,t in zip((101,1009,10009,100003),ts)]
    factors=sum(blocks,[]); primes=[p for p,_ in factors]; W=lcm(*ts)
    offsets=[sum(5*t for t in ts[:j]) for j in range(k)]; weights=[W//t for t in ts for _ in range(5*t)]
    q=1
    for p in primes:q*=p
    words=[tuple((a+b*j)%5 for j in range(k)) for a,b in product(range(5),repeat=2)]
    supports=[tuple(offsets[j]+ts[j]*c+r for j,c in enumerate(w) for r in range(ts[j])) for w in words]
    d=min(sum(weights[p] for p in set(s)-set(t)) for s,t in combinations(supports,2));tw=k*W
    def points(color):
        out=[]
        for s in supports:
            for v in product((0,1),repeat=k):
                sig=tuple(v[j] if r==0 else color for j in range(k) for r in range(ts[j]))
                den=prod(conj(factors[i][1]) if bit==0 else factors[i][1] for i,bit in zip(s,sig))
                coord=divide((u*q,0) if color==0 else (0,q),den)
                out.append((dict(zip(s,sig)),coord))
        return out
    A,B=points(0),points(1);m,n=len(A),len(B);assert len({p for _,p in A+B})==m+n
    D=set();gg=0;outside=0;shared=0;overlap=0;bad=0;maxgood=0;hist=Counter();flip_checks=0
    for bsi,(v,b) in enumerate(B):
        # Independently audit the per-support 1/2 outside-erasure budget.
        outside_per_support=Counter(); eligible_per_support=Counter()
        for ai,(s,a) in enumerate(A):
            L=norm((a[0]-b[0],a[1]-b[1]));D.add(L);gg=gcd(gg,L)
            assert L==norm(a)+norm(b)-2*(a[0]*b[0]+a[1]*b[1])
            inter=s.keys()&v.keys(); same={p for p in inter if s[p]==v[p]}; opp=inter-same
            assert all(L%primes[p]==0 for p in same) and all(L%primes[p] for p in opp)
            ev={p for p in v.keys()-s.keys() if L%(primes[p]**2)==0}
            e0=sum(weights[p] for p in ev);h=sum(weights[p] for p in same);e=e0+h
            outside+=e0;shared+=h;overlap+=sum(weights[p] for p in inter);hist[e]+=1
            observed={p for p in s if L%primes[p]} | {p for p in range(len(primes)) if p not in s and L%primes[p]**2}
            assert observed<=v.keys() and sum(weights[p] for p in observed)+e==tw
            if e>=d:bad+=1
            for p in v.keys()-s.keys():
                idx=(ai//(2**k),p);eligible_per_support[idx]+=1
                if p in ev:outside_per_support[idx]+=1
        for idx,c in eligible_per_support.items():
            assert 2*outside_per_support[idx]<=c;flip_checks+=1
    for s,a in A:
        good=Counter()
        for v,b in B:
            L=norm((a[0]-b[0],a[1]-b[1]));observed={p for p in s if L%primes[p]} | {p for p in range(len(primes)) if p not in s and L%primes[p]**2}
            if tw-sum(weights[p] for p in observed)<d:good[L]+=1
        assert max(good.values(),default=0)<=2
        maxgood=max(maxgood,sum(good.values()))
    assert 2*outside<=m*n*tw-overlap and shared<=overlap
    assert overlap*5==m*n*tw
    assert 2*len(D)*m>=m*n-bad and bad*d<=shared+outside
    assert all(gg%p for p in primes)
    return dict(k=k,ts=ts,scale=u,n=n,weight_scale=W,t_weight=tw,d_weight=d,pairs=m*n,palette=len(D),gcd=gg,shared_same_weight=shared,overlap_weight=overlap,outside_erasure_weight=outside,bad=bad,max_good_pin=maxgood,hist=dict(hist),flip_budget_checks=flip_checks,uniform_lower_num=n*(10*d-6*tw),uniform_lower_den=20*d,primes=primes)

if __name__=='__main__':
    print(json.dumps([experiment(k,ts,u) for k,ts in ((3,(1,2,3)),(4,(1,2,3,4))) for u in (1,3)],indent=2))
