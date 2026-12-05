from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement

from verify_prefix_transplant import b3, normalized_rows


def graft(P,T):
    m=len(P); modulus=m+1; high=P[-1]
    residue=next(j for j in range(modulus) if all(x%modulus!=j for x in P))
    r=3*high+1+(residue-3*high-1)%modulus
    grouped=defaultdict(list)
    tagged=[(p,None) for p in P]+[(r+modulus*t,t) for t in T]
    for triple in combinations_with_replacement(tagged,3):
        val=sum(v for v,_ in triple)
        vals=[t for _,t in triple if t is not None]
        grouped[val].append(vals)
    removed=set();graph=defaultdict(set);types=defaultdict(int)
    ordinary={b-a:(a,b) for a,b in combinations(T,2)}
    for representations in grouped.values():
        for left,right in combinations(representations,2):
            if len(left)>len(right):left,right=right,left
            kind=(len(left),len(right));types[kind]+=1
            points=set(left+right)
            if kind in {(1,1),(1,2)}:removed|=points
            elif kind==(2,2):
                d=abs(sum(left)-sum(right))
                if d in ordinary:removed.update(ordinary[d]);continue
                for t in points:graph[t].update(points-{t})
            elif kind==(1,3):
                for t in points:graph[t].update(points-{t})
            else:raise AssertionError(kind)
    h=m*(m+1)//2;u=m*(m-1)//2
    B=h*(h-1)+3*h*m+2*u;K=6*m*m+1
    assert len(removed)<=B and all(len(v)<K for v in graph.values())
    selected=set()
    for i,t in enumerate(T,1):
        if t not in removed and not graph[t]&selected:selected.add(t)
        assert K*len(selected)+B>=i
    actual=P+tuple(r+modulus*t for t in sorted(selected))
    assert b3(actual)
    return types


if __name__=='__main__':
    rows=normalized_rows()
    # Include sparse old landmarks and long, genuine B3 tails.
    P_more=[tuple(mult*x for x in p) for mult in (4,9,27) for p in rows[::15]]
    P_more += [(0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566)]
    tails=rows[::5]+[(0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566),
                        (0,5,14,25,78,99,200,329,353,565,842,1060,1468,1784,2065)]
    total=0;counts=defaultdict(int)
    for P in rows+P_more:
        for T in tails:
            for kind,n in graft(P,T).items():counts[kind]+=n
            total+=1
    print('grafts',total,'observed collision types',dict(sorted(counts.items())))
