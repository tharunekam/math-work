"""Generate exhaustive coefficient-equality strata for any anchored double-hexagon witness."""
from itertools import combinations
from functools import lru_cache
import sys
from hexagon_masks import SITES, squared, triple, wedge, dot, normal, linekey, line, normalize, duplicate_points


def rank1(E):
    pivot=next(i for i,t in enumerate(E) if t)
    out=[]
    for k in range(4):
        if k==pivot:continue
        v=[0]*4;v[k]=E[pivot];v[pivot]=-E[k];out.append(tuple(v))
    return tuple(out)

def main():
    forms=sorted({squared(p,q) for p,q in combinations(SITES,2)})
    indices={v:i for i,v in enumerate(forms)}
    triples=sorted({normalize(triple(p,q,s)) for p,q,s in combinations(SITES,3)})
    tindices={v:i for i,v in enumerate(triples)}
    print(len(forms),len(triples))
    for f in forms+triples:print(*f)
    print(*(indices[squared(p,q)] for p,q in combinations(SITES,2)))
    print(*(tindices[normalize(triple(p,q,s))] for p,q,s in combinations(SITES,3)))
    anchor=sorted({squared(SITES[0],q) for q in SITES[1:]})
    Es={normal(p,q) for p,q in combinations(anchor,2)}
    Fs={normal(p,q) for p,q in combinations(forms,2)}
    qs=set(duplicate_points());seen=set();ir=0;r1=0
    for E in sorted(Es):
        if not any(E[1:]):continue
        print(3,*sum(rank1(E),()));r1+=1
        for F in Fs:
            W=linekey(E,F)
            if W in seen or not any(W):continue
            seen.add(W);out=line(W)
            if out is None:continue
            if out[0]=='Q':qs.update(out[1])
            else:
                P,Q=out[1]
                assert dot(E,P)==dot(E,Q)==dot(F,P)==dot(F,Q)==0
                print(2,*P,*Q);ir+=1
    for P in sorted(qs):print(1,*P)
    print('planes',r1,'rank2_total',len(seen),'real_quadratic',ir,'rational_parameters',len(qs),file=sys.stderr)

if __name__=='__main__':main()
