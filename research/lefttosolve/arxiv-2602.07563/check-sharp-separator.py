"""Exact Bernstein certificates for the 49 transformed rank-four coefficient polynomials.

The interval variable is t>=0, lambda=(430+431t)/(400(1+t)).
An independent reversal of the summation order avoids a search over signs.
"""

from fractions import Fraction
from math import comb, gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "wastlund-rank4"))
from check_rank4_bridge import actual


def linear_powers(a, b, n):
    return [comb(n, j) * a ** (n-j) * b**j for j in range(n+1)]


def multiply(left, right):
    output = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            output[i+j] += a*b
    return output


def run():
    P, *_ = actual()
    # At monomial offset (a,b), keep a coefficient for each of seven
    # powers in t and w. These are ordinary integer coefficient arrays.
    cells = {(a,b): [[0]*7 for _ in range(7)] for a in range(7) for b in range(7)}
    wp = [multiply(linear_powers(1,2,k),linear_powers(2,1,6-k)) for k in range(7)]
    tp = [multiply(linear_powers(430,431,k),linear_powers(1,1,6-k)) for k in range(7)]
    for (i,j,k),val in P.items():
        a,b=i+k-4,j+k-4
        assert 0<=a<=6 and 0<=b<=6 and 0<=k<=6
        val=int(val)*1600**(6-k)
        for A in range(a+1):
            for B in range(b+1):
                mass=val*comb(a,A)*comb(b,B)*4**(a-A+b-B)
                row=cells[A,B]
                for s in range(7):
                    for w in range(7):
                        row[s][w]+=mass*tp[k][s]*wp[k][w]
    mn_alpha = mn_gap = None
    bad=[]
    for (a,b),rows in cells.items():
        for t,q in enumerate(rows):
            alpha=sum(q)
            beta=[-sum(q[i+1:]) for i in range(6)]
            gap=alpha+2*beta[0]-2*sum(map(abs,beta[1:]))
            if a or b:
                if mn_alpha is None or alpha<mn_alpha: mn_alpha=alpha
                if alpha<=0: bad.append((a,b,t,'alpha',alpha))
            if mn_gap is None or gap<mn_gap: mn_gap=gap
            if gap<=0: bad.append((a,b,t,'gap',gap))
    assert not bad
    assert mn_alpha==194725201056425743788 and mn_gap==84007693562220000000

    square=[0]*7
    for (i,j,k),v in P.items():
        square[k]+=int(v)*4**(i+j+k)
    content=gcd(*square)
    primitive=[v//content for v in square]
    assert primitive==[864,-3048,4380,-3307,1404,-324,32]
    # Compare all transformed coefficients at the exceptional offset.
    expect=[Fraction(3**6,16)*content*sum(primitive[k]*400**(6-k)*tp[k][d]
             for k in range(7)) for d in range(7)]
    assert expect==[sum(row) for row in cells[0,0]]
    assert expect[0]>0 and expect[-1]<0
    # Positive coefficients of -(400(1+t))^5 p'((430+431t)/(400(1+t))).
    deriv=[-(k+1)*primitive[k+1] for k in range(6)]
    drows=[multiply(linear_powers(430,431,k),linear_powers(1,1,5-k)) for k in range(6)]
    dcert=[sum(deriv[k]*400**(5-k)*drows[k][j] for k in range(6)) for j in range(6)]
    assert all(v>0 for v in dcert)
    print('343 gap coefficients and 336 nonexceptional alpha coefficients strictly positive.')
    print('minimum nonexceptional alpha:',mn_alpha,'minimum gap:',mn_gap)
    print('square sextic:',primitive,'minus-derivative minimum:',min(dcert))
    return cells


if __name__=='__main__':
    run()
