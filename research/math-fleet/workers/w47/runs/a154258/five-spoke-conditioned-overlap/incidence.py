from split_budget import *
from collections import Counter

def exact_period(p,T,qs):
    return fib(T,p)==(0,1) and all(fib(T//q,p)!=(0,1) for q in (2,*qs,*((3,) if T%3==0 else ())))

def max_incidence(p,D,s,t):
    a=[fib(s+6*i,p)[0] for i in range(D)]
    b=[pow(fib(t+6*j,p)[0],2,p) for j in range(D)]
    assert len(set(a))==D
    h=Counter((x+y)%p for x in a for y in b)
    return max(h.values())

@lru_cache(None)
def costs(qs,s,t):
    D=prod(qs); out=[]
    for m,row in zip((1,3),split(qs)):
        k,found,unknown,bits=row
        val=Q(unknown,D); actual=[]
        for p in found:
            if not exact_period(p,2*m*D,qs):continue
            hits=max_incidence(p,D,s,t) if D<=1000 else D
            val+=Q(hits,D*D);actual.append((p,hits))
        out.append((val,actual))
    return out

def profile(qs,s,t):
    rows={S:costs(S,s,t) for S in subsets(qs) if S}
    val=sum((r[0][0]+r[1][0] for r in rows.values()),Q(0))
    print('COMPONENT',qs,'base',(s,t),'budget',val,float(val),flush=True)
    for S,r in rows.items():print(S,r,flush=True)
    return val
if __name__=='__main__':
    for qs in [(7,11,13,17),(11,13,17,19),(19,23,29,31),(7,23,29,31)]:
        for s,t in [(2,0),(4,0),(2,2),(4,2)]:profile(qs,s,t)
