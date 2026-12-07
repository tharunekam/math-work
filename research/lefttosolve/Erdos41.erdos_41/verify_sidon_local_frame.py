"""Exact checks of the small-ball frame recurrence and the Sidon projection variance."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json


def projection_audit(row):
    n=len(row)
    assert n&(n-1)==0
    for rank in range(1,n+1):
        data=Counter()
        for i,x in enumerate(row):
            for j,y in enumerate(row):
                p=sum((-1)**((i & l).bit_count()+(j & l).bit_count()) for l in range(rank))
                data[x-y]+=p
        assert data[0]==n*rank
        actual=sum(v*v for k,v in data.items() if k!=0)
        assert actual==n*n*rank-n*rank**2
    return n


def main():
    rows=[]
    for tail in combinations(range(1,19),3):
        r=(0,*tail)
        sums=[x+y for x,y in combinations_with_replacement(r,2)]
        if len(sums)==len(set(sums)): rows.append(r)
    rows += [(0,4,7,27,32,93,137,212),(0,3,8,26,43,107,161,267)]
    configs=sum(projection_audit(row) for row in rows)
    cases=0
    for m in range(2,13):
        for r in [F(1), F(1,2), F(1,17), F(1,1024)]:
            exponent=0
            for k in range(1,m):
                b=r/(1024*m)
                multiplier=r*r / (4*96**2*k) * (r/17)**(4*k)
                assert multiplier >= b**(4*k+4)
                exponent=2*exponent+4*k+4
                assert exponent+4*(k+1)+8==6*2**(k+1)
                cases+=1
            assert exponent<=6*2**m
    print(json.dumps({"sidon_rows":len(rows),"hadamard_projections":configs,
        "frame_recurrences":cases,"sha256":sha256(Path(__file__).read_bytes()).hexdigest()},sort_keys=True))


if __name__=="__main__":
    main()

