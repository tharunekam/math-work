"""Certify pole/zero real-part comparisons with exact rational Routh arrays."""
from collections import Counter
from fractions import Fraction as F
from math import comb,gcd,lcm
import json
import sys

from review_square_orders import reconstruct


def left_count(poly, a):
    """Count roots of P with Re(z)<a, certifying no roots on the vertical line."""
    degree=len(poly)-1
    transform=[F(0)]*(degree+1)
    for j,c in enumerate(poly):
        for i in range(j+1):
            transform[i]+=c*comb(j,i)*(-1)**i*a**(j-i)
    denominator=lcm(*(v.denominator for v in transform))
    top=[int(v*denominator) for v in reversed(transform)]
    if top[0]<0:
        top=[-v for v in top]
    width=(degree+2)//2
    old=(top[::2]+[0]*width)[:width]
    cur=(top[1::2]+[0]*width)[:width]
    assert old[0] and cur[0]
    signs=[old[0]>0,cur[0]>0]
    for _ in range(degree-1):
        row=[cur[0]*x-old[0]*y for x,y in zip(old[1:],cur[1:])]+[0]
        assert row[0], ('axis or exceptional pivot',a)
        factor=(1 if cur[0]>0 else -1)*gcd(*row)
        old,cur=cur,[v//factor for v in row]
        signs.append(cur[0]>0)
    flips=sum(a!=b for a,b in zip(signs,signs[1:]))
    return flips,''.join('+' if p else '-' for p in signs)


def audit(k):
    P,Q,alpha=reconstruct(k)
    degree=len(P)-1
    rates=sorted(1/r for r in alpha)
    violations,signs=left_count(P,F(1))
    print(json.dumps({'k':k,'degree':degree,'left_of_first_pole':violations,
                      'first_pole_signs':signs}),flush=True)
    if violations:
        return
    chosen=sorted(F((k-i)*(k-j),k*(k-i-j)) for i in range(k) for j in range(k-i)
                  if k-i-j>=2)
    fixed=[F((k-i)*(1+i),k) for i in range(k)]
    assert sorted(chosen+fixed)==rates and len(chosen)==degree
    pos=0
    for a,copies in sorted(Counter(chosen).items()):
        count,signs=left_count(P,a+F(1,10**6))
        print(json.dumps({'k':k,'pole':str(a),'chosen_copies':copies,
                          'allowed_earlier':pos,'zeros_left_of_pole_plus_one_millionth':count,
                          'all_pivots':signs}),flush=True)
        if count>pos:
            return
        pos+=copies
    assert pos==degree
    print(json.dumps({'k':k,'strict_matching':True,'fixed_antidiagonal_rates':[str(v) for v in fixed]}),flush=True)


if __name__=='__main__':
    for arg in sys.argv[1:]:
        audit(int(arg))
