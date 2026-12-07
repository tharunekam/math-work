"""Top states for R=r0+r1X+r2X^2+r3X^3+r5X^5. See quintic-construction.md."""
import argparse
import json
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

parent = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(parent / 'pell'))
from inverse_cubic import high_rows


def valuation(n, p):
    n = abs(n)
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def exclusion(s4,r5,r3):
    a,b=abs(r5),abs(r3)
    if s4%2 or a%8 or b%8 or b%5:
        return 'coefficient reductions'
    if valuation(a,2)==3:
        return 'twos in group five'
    if s4%20==0 and a%5==0:
        if valuation(a,2)==4:
            return 'joint restrictions in group five'
        if valuation(b,5)==1 and valuation(a,5)>=2:
            return 'fives in group six'
        b2=valuation(b,2)
        odd_order=2*b2-3
        if (2*b2<4+valuation(a,2) and min(2*valuation(b,5),valuation(a,5)+1)>=odd_order
                and valuation(s4,2)+2>odd_order):
            return 'odd square valuation in group six'
    return None


def upper_rational_root(x):
    # An intentionally outward integer bound.
    n=(x.numerator+x.denominator-1)//x.denominator
    s=isqrt(n)
    return s if s*s==n else s+1


def cutoff(s4,r5,r3):
    a,b=abs(r5),abs(r3)
    M=F(40*s4,a)
    K=F(19,40)*(M*M+F(40*b,a))
    L=F(38*b*s4,a)
    N=F(19*b**3,40*a)
    z=1
    while True:
        V=(L/z+upper_rational_root((L/z)**2+4*(K+N/z**2)))/2
        D=K+L*V/z+N/z**2
        eta=(F(40,19)*(1-2*s4*V/z)-F(b*b,z*z))/(2*a)
        if eta>0 and eta*eta*z>10*D*D/z+40*D*V/s4+8*D*M/s4:
            return z
        z*=2


def run(maximum):
    rows=[]
    for s4 in range(1,maximum+1):
        for r5,r3,seam,top in high_rows(s4):
            reason=exclusion(s4,r5,r3)
            rows.append(dict(s4=s4,r5=r5,r3=r3,seam=seam,top=top,exclusion=reason,
                             **({'s3_strict_upper_bound':cutoff(s4,r5,r3)} if reason is None else {})))
    from collections import Counter
    return dict(leading_interval=[1,maximum],top_state_count=len(rows),
                counts=dict(Counter(row['exclusion'] or 'surviving top' for row in rows)),
                survivors=[row for row in rows if row['exclusion'] is None],full_root_solved=False)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('maximum',type=int)
    args=parser.parse_args()
    print(json.dumps(run(args.maximum),indent=2))
