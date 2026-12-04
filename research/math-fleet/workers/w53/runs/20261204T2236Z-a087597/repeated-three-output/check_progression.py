"""Independent exact checks of the long-division obstruction and forced-coefficient valuations."""
from fractions import Fraction
from math import comb, gcd
import json


def v11(x):
    num,den = x.as_integer_ratio()
    def valuation(v):
        result=0
        while v%11==0:
            result+=1
            v//=11
        return result
    return valuation(num)-valuation(den)


def digit(n,d):
    z=n*pow(d,-1,10)%10
    return z,(n-d*z)//10


def long_division(q,e):
    d=q*11**e
    classes=0
    total=0
    empty=0
    for residue in range(1,11*q+1):
        if gcd(residue,d)!=1:
            continue
        negative=residue-d
        seen=set()
        zeros=0
        while negative not in seen:
            assert -d<negative<0 and negative%(11*q)==residue%(11*q)
            seen.add(negative)
            first,step=digit(negative,d)
            second,negative=digit(step,d)
            zeros += first==second==0
        assert len(seen)==11**(e-1)
        classes+=1
        total+=len(seen)
        empty+=not zeros
    assert not empty
    return {"q":q,"e":e,"classes":classes,"visited_states":total,"classes_without_00":empty}


def main():
    rows=[long_division(q,e) for q in (1,3,9) for e in (3,4)]
    for j in range(2,201):
        binom=Fraction(1)
        for k in range(j):
            binom*=Fraction(1-2*k,2*(k+1))
        assert abs(binom)==Fraction(comb(2*j-2,j-1)//j,2**(2*j-1))
        # a=2, ell=0, t=0 gives U=4/3, C=5/22.
        constant=Fraction(4,3)*binom*Fraction(5,22)**j
        assert v11(constant)<=-2
        assert v11((constant**2-1)/8)==2*v11(constant)
    print(json.dumps({"division":rows,"coefficient_checks":199},indent=2))


if __name__=="__main__":
    main()
