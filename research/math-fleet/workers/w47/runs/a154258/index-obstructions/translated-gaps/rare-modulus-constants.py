"""Exact rational arithmetic for the upper bound on exceptional moduli."""
from fractions import Fraction as F
from math import factorial, prod
import json

def exp_lower(x, n):
    return sum((x**i / factorial(i) for i in range(n+1)), F(0))

B = 6*3**35
small = [3,5,7,11,13,17,19,23,29,31]
assert exp_lower(F(2303,1000), 20) > 10
assert exp_lower(F(5535,1000), 35) > 110*F(2303,1000)
# log(10)>2 follows from e<3; the lower bound on log(2) uses atanh(1/3).
assert 2*(F(1,3)+F(1,81)) > F(69,100)
assert F(5535,1000)+F(262,1000)-F(1,2)+F(1,220**2) < F(53,10)
assert 7*(F(53,10)-sum(F(1,p) for p in small)) < 43*F(69,100)
head = F(2**43,8**36)*prod(F(p+7,p) for p in small)
tail = F(56*B**2,10**55)
assert head+tail < F(5,10**18)
print(json.dumps(dict(B=B,small=small,
    head_fraction=[head.numerator,head.denominator],
    tail_fraction=[tail.numerator,tail.denominator],
    combined_fraction=[(head+tail).numerator,(head+tail).denominator],
    target="5/10^18",strict=True)))
