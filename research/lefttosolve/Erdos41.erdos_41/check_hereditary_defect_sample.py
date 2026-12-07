"""Enumerate all hereditary subgroup ranges on the actual seven-site row."""
from itertools import combinations
from sympy import Matrix, zeros
from sympy.matrices.normalforms import hermite_normal_form
from functools import lru_cache
import json

def main():
    row=(0,1,4,26,38,83,126)
    n=len(row)
    vset=[]
    for s in (0,1):
        support=tuple(range(s,s+6))
        for a in [t for t in combinations(support,3) if s in t][:5]:
            vect=tuple(int(i in a)-(i in support and i not in a) for i in range(n))
            assert 0<abs(sum(i*j for i,j in zip(row,vect)))<300
            vset.append(vect)
    e=len(vset)
    full=(1<<e)-1
    @lru_cache(None)
    def lattice(mask):
        r=[v for i,v in enumerate(vset) if mask>>i&1]
        return hermite_normal_form(Matrix(r).T if r else zeros(n,0))
    subgroup={sum(1<<i for i in range(e) if lattice(mask|1<<i)==lattice(mask)) for mask in range(1<<e)}
    ranges=set()
    for U in range(1<<n):
        inside=sum(1<<i for i,v in enumerate(vset) if all(not c or U>>j&1 for j,c in enumerate(v)))
        ranges.update((full^t)&inside for t in subgroup)
    report={}
    for den in (2,3,4):
        heavy=[r for r in ranges if den*r.bit_count()>=e]
        for size in range(1,e+1):
            samples=[s for s in range(1<<e) if s.bit_count()==size and
                     all(4*den*(s&r).bit_count()>=size for r in heavy)]
            if samples:break
        report[den]=dict(minimumSize=size,numberAtMinimum=len(samples),heavyHereditaryRanges=len(heavy))
    print(json.dumps(dict(siteSubsets=1<<n,subgroupTraces=len(subgroup),hereditaryRanges=len(ranges),
                          certificates=report),indent=2))

if __name__=='__main__':
    main()
