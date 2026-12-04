from itertools import combinations
from collections import Counter
from functools import cache
from bisect import bisect_left
from math import ceil
@cache
def data(s):
    ps=[1<<i for i in range(s)]
    masks={sum(v) for k in range(3) for v in combinations(ps,k)}
    E=sorted(masks | {(1<<s)+x for x in [0]+ps}|{2<<s})
    D=sorted({abs(a-b) for a in masks for b in masks})
    return E,D
@cache
def holes(s,d):
    E,D=data(s)
    return d*(d-1)//2-sum(d-k for k in D if 0<k<d)
@cache
def segments(s,w):
    E,D=data(s);E=sorted(E)
    levels=[]
    for k in range(1,len(E)+1):
        S=[]
        for a,b in zip(E,E[k-1:]):
            x=b-w+1;y=a
            if x<=y:
                if S and S[-1][1]>=x-1:S[-1][1]=y
                else:S.append([x,y])
        if not S:break
        levels.append((sum(y-x+1 for x,y in S),[c-b-1 for (a,b),(c,dd) in zip(S,S[1:])]))
    return levels
def ceildiv(a,b):return -(-a//b)
def upper(s,w,d):
    L=segments(s,w)
    N=[k+d-1+sum(min(d-1,g) for g in gaps) for k,gaps in L]+[0]
    hist=[(k+1,n-nt) for k,(n,nt) in enumerate(zip(N,N[1:])) if n!=nt]
    K=2*holes(s,d);scale=64
    def price(p):
        val=p*K
        for b,n in hist:
            z=ceildiv(b*scale,p)
            val+=n*(b*scale*z-p*z*(z-1)//2)
        return val
    lo,hi=1,N.__len__()*scale
    while hi-lo>6:
        a=lo+(hi-lo)//3;b=hi-(hi-lo)//3
        if price(a)<=price(b):hi=b
        else:lo=a
    p=min(range(lo,hi+1),key=price)
    return price(p)//(d*scale),d,p

def replay():
    from fractions import Fraction
    from pathlib import Path
    import json
    source=Path(__file__).resolve().parents[2]/'archive/resume-basis'
    old={int(k):Fraction(v) for k,v in json.loads((source/'height3-exact-rooms.json').read_text())['room'].items()}
    records=[(17,4433,320,2144),(18,5643,384,1920),(19,6587,640,1040),
        (20,7359,640,1165),(21,8636,640,1248),(22,10003,768,1109),
        (23,11273,896,960),(24,12535,1024,960),(25,13599,1024,960),(26,14781,1280,848)]
    revised=dict(old);rows={}
    for s,w,d,p in reversed(records):
        E,D=data(s);L=segments(s,w)
        N=[k+d-1+sum(min(d-1,g) for g in gaps) for k,gaps in L]+[0]
        hist={k+1:n-nt for k,(n,nt) in enumerate(zip(N,N[1:])) if n!=nt}
        pair=2*holes(s,d);scale=64
        price_sum=sum(mult*(scale*b*(z:=ceildiv(b*scale,p))-p*z*(z-1)//2) for b,mult in hist.items())
        numerator=price_sum+pair*p
        assert numerator<scale*d*w
        rows[s]=dict(W=w,d=d,p=p,m=scale,low_masks=len(E),pair_budget=pair,upper=numerator//(scale*d),numerator=numerator,denominator=scale*d)
        revised[s]=revised[s+1]+Fraction(w+2,1<<s)
    for s in reversed(range(7,17)):
        revised[s]=old[s]-old[s+1]+revised[s+1]
    assert all(revised[s]<=old[s] for s in old)
    return dict(scope='replacement price certificates for height three; paper/exact-integer replay',rows=rows,
                suffixes={s:dict(revised=str(revised[s]),archived=str(old[s])) for s in old})
if __name__=='__main__':
    import json
    from pathlib import Path
    print(json.dumps(replay(),indent=2))
