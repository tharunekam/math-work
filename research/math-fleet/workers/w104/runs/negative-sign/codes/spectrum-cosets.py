"""Verify the factorial-moment spectrum by direct finite permutation enumeration."""
from collections import Counter
from fractions import Fraction
from itertools import permutations,product
from math import comb,factorial
import json


def formula(L,d,sign,kernel):
    # Return the ordinary x^k coefficients of the finite probability polynomial.
    top=(1 if kernel=='all' else d if kernel=='zero' else 0)
    out=[Fraction(0) for _ in range(L+1)]
    for j in range(L+1):
        mult=1 if j<L-1 else 1+sign
        if j==L:mult*=top
        moment=Fraction(mult,d**j*factorial(j))
        for k in range(j+1):
            out[k]+=moment*comb(j,k)*(-1)**(j-k)
    return out


def audit(L,d):
    tagged=[]
    for perm in permutations(range(L)):
        sign=(-1)**sum(perm[i]>perm[j] for i in range(L) for j in range(i+1,L))
        fixed=sum((v==j)<<j for j,v in enumerate(perm))
        tagged.append((sign,fixed))
    # All d-ary binary translation labels; record their sum and zero set.
    translations=[]
    for vec in product(range(d),repeat=L):
        total=0;zeros=0
        for j,t in enumerate(vec):
            total^=t
            zeros+=(t==0)<<j
        translations.append((total,zeros))
    rows=[]
    for kernel,total in [('all',None),('zero',0),('nonzero',1)]:
        # Keep the sign test and fixed-point counts at the permutation level.
        allowed=Counter(mask for val,mask in translations if total is None or val==total)
        for sign in [-1,0,1]:
            counts=Counter()
            for sgn,mask in tagged:
                if sign and sgn!=sign:continue
                for zero_mask,multiplicity in allowed.items():
                    counts[(mask&zero_mask).bit_count()]+=multiplicity
            n=sum(counts.values())
            expected=formula(L,d,sign,kernel)
            assert [Fraction(counts[k],n) for k in range(L+1)]==expected
            rows.append(dict(L=L,d=d,tag_sign=sign,translations=kernel,
                             states=n,coefficients=[str(c) for c in expected]))
    return rows


if __name__=='__main__':
    print(json.dumps([row for L in range(3,7) for d in (2,4) for row in audit(L,d)],indent=2))
