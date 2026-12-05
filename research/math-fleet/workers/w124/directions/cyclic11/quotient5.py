"""Quotient incidence with the maximum five transversal C11 base rows."""
from itertools import combinations,permutations,product
import json

def pair(a,b):return tuple(sorted((a,b)))
def get():
    allpairs=set(combinations(range(6),2))
    partner={i:i^1 for i in range(6)}
    matching={pair(i,partner[i]) for i in range(6)}
    perms=[]
    for pp in permutations(range(3)):
        for flips in product(range(2),repeat=3):
            perms.append(tuple(2*pp[i//2]+((i%2)^flips[i//2]) for i in range(6)))
    results=set()
    for triples in combinations([tuple(sorted(p)) for p in product([0,1],[2,3],[4,5])],2):
        C=set(combinations(triples[0],2))|set(combinations(triples[1],2))
        if len(C)!=6:continue
        A=allpairs-matching-C
        opts=[[k for k in range(6) if pair(i,k) in A and pair(i^1,k) in C] for i in range(6)]
        for two in product(*opts):
            if len({pair(i,k) for i,k in enumerate(two)})!=6:continue
            if len({pair(i^1,k) for i,k in enumerate(two)})!=6:continue
            def canon(p):
                t=tuple(sorted(tuple(sorted(p[i] for i in v)) for v in triples))
                row=[None]*6
                for i,k in enumerate(two):row[p[i]]=p[k]
                return t,tuple(row)
            results.add(min(canon(p) for p in perms))
    return sorted(results)
if __name__=='__main__':
    for t,rows in get():print(json.dumps(dict(triples=t,two=rows)))
