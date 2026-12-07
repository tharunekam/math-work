"""Check the two degree-2u endpoint coefficient comparisons using exact fractions."""
from fractions import Fraction
import json
from functools import cache


@cache
def moment(order, marks):
    coefficients = [1]
    for e in marks:
        coefficients.append(0)
        for i in range(len(coefficients)-1, 0, -1):
            coefficients[i] += coefficients[i-1] << e
    q = 1
    total = 0
    for i, x in enumerate(coefficients):
        total += q * x
        q *= order+i
    return total


@cache
def gain(d, marks):
    return Fraction(d*moment(d+1, marks), moment(d, marks))


def pair(weights):
    return (sum(weights)**2-sum(w*w for w in weights))/2


def valuation(x):
    def integer(n):
        n=abs(n)
        return (n & -n).bit_length()-1
    return integer(x.numerator)-integer(x.denominator)


count = 0
for h in (6,7,9):
    for shift in (0,4):
        m,M = 2+shift, 2+shift+2*h+8
        dense_high = [m] + list(range(M-h-1,M+1))
        dense_low = list(range(m,m+h+2)) + [M]
        for variant in (0,1,2):
            Qmarks = dense_high + [m+h+2+i for i in range(variant)]
            Dmarks = dense_low + [M-h-2-i for i in range(variant)]
            for small_ord in (True,False):
                initial_D, initial_Q = (1,3) if small_ord else (3,1)
                for K,g,v,t in ((16,6,50,101),(32,14,90,182),(64,22,140,281)):
                    Dbase = tuple(range(1,t+1))
                    Ebase = tuple(range(1,v+1))
                    startD = gain(initial_D, Dbase)*gain(initial_D+1,Dbase)
                    startQ = gain(initial_Q, Ebase)*gain(initial_Q+1,Ebase)
                    posD = startD*pair([Fraction(1<<e) for e in Dmarks])
                    posQ = startQ*pair([Fraction(1<<e) for e in Qmarks])
                    assert posQ-posD > Fraction(v*v*(1<<(2*M)),3)
                    endD = 1/(gain(K-2,Dbase)*gain(K-1,Dbase))
                    endQ = 1/(gain(K+g-2,Ebase)*gain(K+g-1,Ebase))
                    invD = endD*pair([Fraction(1,1<<e) for e in Dmarks])
                    invQ = endQ*pair([Fraction(1,1<<e) for e in Qmarks])
                    # The paper's factor 3v bounds t+K as well as v+K+g.
                    assert t+K <= 3*v
                    assert invD-invQ > Fraction(1,26*v*v*(1<<(2*m)))
                    assert valuation(invQ-invD) == -2*M-1
                    assert valuation(posQ-posD) == 2*m+(2 if small_ord else 3)
                    count += 1
print(json.dumps(dict(exact_endpoint_pairs=count,precision_tests=[6,7,9],
    orientations=2,calculations=["direct real","inverse real","direct valuation","inverse valuation"]),indent=2))
