"""Independent exact rational spot checks for the cyclic-prefix congruence."""

from fractions import Fraction
from math import gcd
import json


def valuation(x, p):
    if not x:
        return float("inf")
    numerator, denominator = x.numerator, x.denominator
    v = 0
    while numerator % p == 0:
        numerator //= p
        v += 1
    while denominator % p == 0:
        denominator //= p
        v -= 1
    return v


def endpoint(u):
    # This routine uses the ordinary decimal, from most to least significant,
    # with no zero added before its first significant digit.
    z = u
    scale = 0
    while z < 1 or z.denominator % 2 == 0 or z.denominator % 5 == 0:
        z *= 10
        scale += 1
    head, remainder = divmod(z.numerator, z.denominator)
    h = str(head)
    r = remainder
    period = []
    while True:
        digit, r = divmod(r*10, z.denominator)
        period.append(digit)
        if r == remainder:
            break
    assert remainder
    hi = int("0" + "".join(str(abs(int(a)-int(b))) for a,b in zip(h,h[1:])))
    boundary = abs(int(h[-1])-period[0])
    # Subsequent digits start with the first-to-second difference. Include
    # the edge from the last digit to the first as the final digit.
    repeated = 0
    for a,b in zip(period,period[1:]+period[:1]):
        repeated = 10*repeated + abs(a-b)
    low = Fraction(boundary,10) + Fraction(repeated,10*(10**len(period)-1))
    return (hi+low)/10**scale, len(h)-1-scale, int(h[0])


def check():
    counts = {"all": 0, "small_normalized": 0, "large_even_valuation_case": 0}
    for c in [23, 253, 759, 1461]:
        for a in [1, 2, 4, 8, 13, 18, 23, 32, 71, 103, 531, 1105, 2401, 4883,
                  7339, 12403, 32151, 349910, 846703]:
            if gcd(a,c) > 1:
                continue
            u = Fraction(a*a,2*c*c)
            v,h,d = endpoint(u)
            t = min(valuation(u,2),valuation(u,5))
            plus = v + d*Fraction(10)**h
            assert valuation(plus,2) >= t-1 and valuation(plus,5) >= t-1
            counts["all"] += 1
            if t-1-h >= 5:
                counts["small_normalized"] += 1
                assert positive_square_excluded_locally(8*v)
            if valuation(u,2) == t and h >= t:
                counts["large_even_valuation_case"] += 1
                assert valuation(8*v,2) == t+2 and (t+2)%2
    return counts


def positive_square_excluded_locally(q):
    if not q:
        return False
    for p, modulus, squares in [(2,8,{1}), (5,5,{1,4})]:
        v = valuation(q,p)
        if v % 2:
            return True
        unit = q/Fraction(p)**v
        if (unit.numerator * pow(unit.denominator,-1,modulus)) % modulus not in squares:
            return True
    return False


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
