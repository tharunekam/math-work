"""Exact Euler-budget certificate for the leaves of the 41-adic supplier forest."""
from fractions import Fraction
from itertools import combinations
from math import prod, isqrt
from pathlib import Path
import json

anchors = [1303, 3301, 3361]
products = [prod(S) for r in range(4) for S in combinations(anchors, r)]
scale = 10**12
small = [d for d in range(2, 1001) if all(d % f for f in range(2, isqrt(d) + 1))]
special = [41983, 131071, 166783]
factor_rows = []
finite = Fraction(0)
rounded = 0
for C in products:
    for b in range(1,26):
        row = []
        for c in range(5):
            p = 2**b * 41**c * C - 1
            witness = next((d for d in small if d < p and p % d == 0),0)
            row.append(witness)
            if p <= 5641 or p == 8191 or witness:
                continue
            contribution = Fraction(4 if p in special else 6, 3 * (p-1))
            finite += contribution
            rounded += -(-contribution.numerator * scale // contribution.denominator)
        factor_rows.extend(row)
# For a tail seed x=2^b*41^c*C >= 4, 2/(x-2) <= 4/x.
# Over-count the two geometric tails separately, including their overlap.
sum_reciprocal_C = sum(Fraction(1,C) for C in products)
tail = 4 * sum_reciprocal_C * Fraction(41,40) * (Fraction(1,2**25) + Fraction(1,41**5))
# The cruder sum 1002/1000 suffices for the entire tail.
assert sum_reciprocal_C < Fraction(1002,1000)
rough_tail = 4 * Fraction(1002,1000) * Fraction(41,40) * (Fraction(1,2**25) + Fraction(1,41**5))
assert Fraction(rounded,scale)+rough_tail < Fraction(175,1000000)
ratio = prod(Fraction(p+1,p) for p in [3,5,7,13,127,163,1303,3301,3361])
assert ratio * (1+Fraction(1,2**32)) * (1+Fraction(1,41**4))/(1-Fraction(175,1000000)) < 2
for p,d in zip(special,[5,11,5]):
    assert (2*p-1)%d==0 and (4*p-1)%3==0
print('anchor products',products)
print('finite rounded units per 10^12:',rounded)
print('finite exact, decimals for inspection:',float(finite))
print('tail upper bounds:',str(tail),str(rough_tail),float(rough_tail))
print('sum upper:',str(Fraction(rounded,scale)+rough_tail))
print('Euler ratio upper:',str(ratio * (1+Fraction(1,2**32)) * (1+Fraction(1,41**4))/(1-Fraction(175,1000000))))
if __name__=='__main__':
    Path(__file__).with_name('base-primes-data.json').write_text(json.dumps(dict(products=products,scale=scale,discounted=special,B=25,C=4,witness=factor_rows,rounded=rounded,tail_num=rough_tail.numerator,tail_den=rough_tail.denominator),separators=(',',':'))+'\n')
