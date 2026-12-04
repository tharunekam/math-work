"""Move the pivot and all three columns across one full rank-six descent class."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import sys
from time import monotonic

import sympy
from column_verify import add, mul, root

where=Path(__file__).resolve().parent
sys.path.insert(0,str(where.parent/'algebra'))
from highrank_four import compare


def points(H, coset="P"):
    rows=(where/'seed_3367_kernel.txt').read_text().splitlines()
    D=F(rows[0])
    P,Q1,Q2,*basis=[tuple(map(F,line.split())) for line in rows[1:]]
    # Columns of the verified unimodular U in seed_3367_reduce.txt.
    U=sympy.Matrix([
        [1,0,0,0,1,0],
        [0,1,0,1,0,0],
        [0,1,-1,0,-1,0],
        [0,0,-1,0,0,1],
        [0,0,0,0,1,0],
        [0,0,1,0,0,0],
    ])
    assert U.det()==-1
    reduced=[]
    for column in range(6):
        S=None
        for i,n in enumerate(U.col(column)):
            S=add(S,mul(int(n),basis[i]))
        reduced.append(S)
    A = tuple(map(F,(where/'seed_3367_fullpoints.txt').read_text().splitlines()[6].split()))
    origins = {"P":P, "A":A, "P+A":add(P,A), "P-A":add(P,(A[0],-A[1])), "zero":None}
    origin = origins[coset]
    values={}
    def expand(start, index, coeff):
        if index==6:
            if start is None:
                assert coset=="zero"
                return
            x,y=start
            assert y*y==x**3+16*D*D
            b=(y+4*D)/(8*D)
            assert b not in (0,1) and b not in values
            values[b]=(None,None,tuple(coeff))
            return
        s=add(start,mul(-H,reduced[index]))
        for n in range(-H,H+1):
            expand(s,index+1,coeff+[n])
            if n!=H:s=add(s,reduced[index])
    expand(origin,0,[])
    bs=[(S[1]+4*D)/(8*D) for S in (P,Q1,Q2)]
    assert coset!="P" or all(b in values for b in bs)
    assert root((bs[1]-bs[0])/(bs[2]-bs[0]))==F(16,9)
    assert len(values)==(2*H+1)**6-(coset=="zero")
    return D,values


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('height',type=int)
    ap.add_argument('primes',type=int,default=19,nargs='?')
    args=ap.parse_args()
    start=monotonic();D,values=points(args.height)
    print('height',args.height,'points',len(values),'signature primes',args.primes,
          'generated in seconds',round(monotonic()-start,2),flush=True)
    result=compare(D,values,numsig=args.primes,symmetric=False)
    print('counts',dict(result),'elapsed seconds',round(monotonic()-start,2),flush=True)
