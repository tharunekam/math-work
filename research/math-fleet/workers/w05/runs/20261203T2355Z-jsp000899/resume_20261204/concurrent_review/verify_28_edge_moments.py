"""Independent integer evaluation of the proposed 28-vertex edge moment bound."""

from fractions import Fraction
from itertools import product
from math import comb, lcm


def main():
    weights = list(map(Fraction, [
        0, "4453/21", "1/2", "10/9", "2809/1428", "59/21", "59/21",
        "59/21", 3, "67/21", "71/21", "710/231", "59/21", "59/21",
        "59/21", 3, "67/21", "71/21", "25/7", "79/21", "2503/420",
        "83/21", "83/21", "284/77", "71/21", "25/7", "79/21", "814/63",
    ]))
    vertex_weight = Fraction(2442, 7)
    # Affine expansion by component multiplicity. The coefficient of m2
    # also depends on the sum of the same-color endpoint degrees.
    coeff = list(map(Fraction, [
        "55/126", "-5/7", "-4/63",
        "145/357", "-1537/714",
        1, "-118/21",
        "8/21",
    ]))
    # Verify the expansion independently against the five original multipliers.
    assert coeff[0] == Fraction(1,18) + Fraction(8,21)
    assert coeff[1] == -6*Fraction(1,18) - Fraction(8,21)
    assert coeff[2] == -Fraction(8,21)/6
    assert coeff[4] == -Fraction(53,10) * coeff[3]
    assert coeff[6] == -4-Fraction(22,15)-Fraction(8,21)*Fraction(6,15)
    denominator = lcm(2, *(q.denominator for q in [*weights, *coeff, vertex_weight]))
    def integer(q):
        scaled = denominator*q
        assert scaled.denominator == 1
        return scaled.numerator
    y = list(map(integer, weights))
    a,b,c,d,e,f,g,i = map(integer, coeff)
    types = shifts = ties = 0
    tightest = None
    for m1,m2,m3,m4 in product(range(7),range(4),range(4),range(4)):
        k = m1+2*m2+3*m3+4*m4
        if (m2 or m3 or m4) and m1+m2+m3+m4>3: continue
        if m4 and k>6: continue
        types+=1
        for left in range(1,28):
            for right in range(left,28):
                if k>left-1 or k>right-1 or (left-1)+(right-1)-k>26:
                    continue
                adjustment = (m2*(a*k+b+c*(left+right))
                              +m3*(d*k+e)+m4*(f*k+g)+i*(m1==6))
                slack = y[left]+y[right]+adjustment - k*denominator
                assert slack >= 0, (m1,m2,m3,m4,left,right)
                ties += slack == 0
                shifts+=1
                if slack>0 and (tightest is None or slack<tightest):
                    tightest = slack
    star=integer(vertex_weight)
    vertex_ties=0
    for red in range(28):
        blue=27-red
        slack=star-red*y[red]-blue*y[blue]-3*red*blue*denominator//2
        assert slack>=0
        vertex_ties+=slack==0
    assert 28*vertex_weight < 3*comb(28,3)
    print("common-neighborhood multisets", types)
    print("edge records, tight", shifts, ties)
    print("least positive edge slack", Fraction(tightest, denominator))
    print("ordered color-degree pairs, tight", 28, vertex_ties)
    print("counting contradiction", 28*vertex_weight, "<", 3*comb(28,3))


if __name__ == "__main__":
    main()
