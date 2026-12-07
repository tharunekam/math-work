from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json, random

def pair(x,i,j):
    a,b=x[i],x[j]
    if a in (0,1) or b in (0,1):return [(x,F(1))]
    lo=min(a,1-b);hi=min(1-a,b)
    out=[]
    for t,p in [(-lo,hi/(lo+hi)),(hi,lo/(lo+hi))]:
        y=list(x);y[i]+=t;y[j]-=t;out.append((tuple(y),p))
    return out

def matchings(inds):
    if not inds:yield ();return
    i=inds[0]
    for j in inds[1:]:
        sub=tuple(x for x in inds[1:] if x!=j)
        for m in matchings(sub):yield ((i,j),)+m

@lru_cache(None)
def finish(x):
    frac=[i for i,v in enumerate(x) if 0<v<1]
    if not frac:return {sum((int(v)<<i) for i,v in enumerate(x)):F(1)}
    assert len(frac)>=2
    out=defaultdict(F)
    for y,p in pair(x,*frac[:2]):
        for m,q in finish(y).items():out[m]+=p*q
    return dict(out)

def match_round(x):
    m=len(x)
    if m%2:x=x+(F(0),)
    matches=list(matchings(tuple(range(len(x)))))
    out=defaultdict(F)
    for M in matches:
        outcomes=[(x,F(1,len(matches)))]
        for i,j in M:outcomes=[(z,p*q) for y,p in outcomes for z,q in pair(y,i,j)]
        for y,p in outcomes:
            for mask,q in finish(y).items():out[mask]+=p*q
    return out

def original(x):
    D=len(x);t=F(1,D+1);lo=[i for i,v in enumerate(x) if v<t];hi=[i for i,v in enumerate(x) if v>1-t]
    mid=[i for i in range(D) if i not in lo+hi];A=sum((x[i] for i in lo),F(0));B=sum((1-x[i] for i in hi),F(0))
    vals=tuple(x[i] for i in mid)+( (A,) if lo else ())+( (1-B,) if hi else ())
    dist=defaultdict(F)
    for m,p in match_round(vals).items():
        mask=sum(1<<i for j,i in enumerate(mid) if m>>j&1)|sum(1<<i for i in hi)
        ls=[(0,F(1))]
        hs=[(0,F(1))]
        if lo and (m>>len(mid)&1):ls=[(1<<i,x[i]/A) for i in lo if x[i]]
        if hi and not (m>>(len(mid)+bool(lo))&1):hs=[(1<<i,(1-x[i])/B) for i in hi if x[i]<1]
        for (one,r),(miss,s) in product(ls,hs):dist[(mask|one)^miss]+=p*r*s
    return dist

def test(x):
    D=len(x);p=F(D*D,D*D+1);d=original(x);k=sum(x)
    assert sum(d.values())==1 and all(q>=0 and m.bit_count()==k for m,q in d.items())
    for i,a in enumerate(x):assert sum(q for m,q in d.items() if m>>i&1)==a
    for i,j in combinations(range(D),2):
        a,b=x[i],x[j];joint=sum(q for m,q in d.items() if m>>i&1 and m>>j&1)
        L=max(0,a*(b-1+p),b*(a-1+p),p*(a+b-1))
        assert p*joint<=L
    return len(d),D*(D-1)//2

rng=random.Random(3349);cases=[]
for D in range(2,8):
    for _ in range(18):
        nums=[rng.randrange(21) for _ in range(D-1)];nums.append((-sum(nums))%20);cases.append(tuple(F(n,20) for n in nums))
for nums in [[1,1,19,19,8,12],[1,2,17,19,9,12],[1,1,1,17,19,1],[0,0,0,20,20],[1,1,18,20,19,1],[1,2,3,14,19,1]]:
    cases.append(tuple(F(n,20) for n in nums))
receipts=[test(x) for x in cases]
for D in range(4,101,2):
    p=F(D-1,D);k=D//2
    assert F(D*(D-1),8)*(2*p-1)==p*k*(k-1)/2
print(json.dumps({'exact_joint_distributions':len(cases),'positive_or_zero_recorded_support_outcomes':sum(r[0] for r in receipts),
                  'simultaneous_pair_inequalities':sum(r[1] for r in receipts),'complete_graph_threshold_controls':49},indent=2))
