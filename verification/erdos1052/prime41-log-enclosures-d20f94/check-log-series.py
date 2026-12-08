"""Certify the three floors with rational positive-term logarithm intervals.

For 0 < y < 1 and q=(1+y)/(1-y), integrate the finite geometric identity
1/(1-t^2) = sum(t^(2j), 0 <= j < n) + t^(2n)/(1-t^2) from 0 to y.
The integral of 2/(1-t^2) is log(q). Bounding the final denominator by
1/(1-y^2) gives the rigorous upper remainder implemented below.
"""
from fractions import Fraction
from decimal import Decimal, ROUND_FLOOR, localcontext

SCALE = 10**30
CELLS = [
    (41, 32, 357552004618083693165971307522),
    (5, 4, 321928094887362347870319429489),
    (100006, 100000, 86559105706133573143891833),
]

def natural_log_interval(a, b, terms):
    y = Fraction(a-b, a+b)
    assert 0 < y < 1
    total = 2 * sum((y**(2*j+1) / (2*j+1) for j in range(terms)), Fraction())
    upper = total + (2 * y**(2*terms+1)) / ((2*terms+1) * (1-y*y))
    return total, upper

def decimal(value):
    with localcontext() as ctx:
        ctx.prec = 12
        ctx.rounding = ROUND_FLOOR
        return Decimal(value.numerator) / Decimal(value.denominator)

for a,b,expected in CELLS:
    for terms in range(1,65):
        num_lo, num_hi = natural_log_interval(a,b,terms)
        den_lo, den_hi = natural_log_interval(2,1,terms)
        lower = SCALE * num_lo / den_hi
        upper = SCALE * num_hi / den_lo
        if expected < lower < upper < expected+1:
            print(f"{a}/{b}: floor={expected}, shared terms={terms}, "
                  f"left slack>{decimal(lower-expected)}, right slack>{decimal(expected+1-upper)} (slacks rounded down)")
            break
    else:
        raise ArithmeticError((a,b))
endpoint_margin = Fraction(2*SCALE, 2**761-1)
assert endpoint_margin < 1
print(f"Lower endpoint: 2*S/(2^761-1) approximately {decimal(endpoint_margin)} < 1; all comparisons exact.")
