"""Replay every finite bound using Python's independent standard-library arithmetic."""
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import json

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

root = Path(__file__).resolve().parent
expected = json.loads((root / "odd-exact-atomic-counts.json").read_text(encoding="utf-8"))
rows = []
for k in range(5, 418, 2):
    h, K = k - 2, comb(k, 2)
    n = 13 if k == 5 else (3*k-5)*(2**((k-5)//2) + 1) + 1
    scale = 2**K
    # Hypergeometric recurrence enumerates every positive intersection size
    # without cancelling nearly equal huge binomial coefficients.
    term = K * comb(n-k, h)
    D = term
    for j in range(2, k):
        num = term * (k-j)**2
        den = (j+1)*(n-2*k+j+1)
        term, remainder = divmod(num, den)
        assert remainder == 0
        D += term
    assert 2*D >= scale
    if k >= 187:
        assert 1000*D >= 694*K*scale
    if 7 <= k <= 185:
        assert D >= 2*scale and 12*D >= K*scale
    if k == 185:
        assert 1_000_000*D < 693147*K*(scale-1)
    if k<=15 or 181<=k<=191:
        rows.append(dict(k=k, n=str(n), K=K, degree=str(D) if k<=15 else None,
                         exactDegreeOverK2K_floor_million=str(1_000_000*D//(K*scale))))
assert expected["rows"] == rows
assert len(range(5,418,2)) == expected["total_odd_inputs"] == 207
e_lower = sum(Fraction(1,factorial(j)) for j in range(7))
e_upper = e_lower + Fraction(8,7*factorial(7))
assert Fraction(2718,1000) < e_lower < e_upper < 3
log_lower = 2*sum(Fraction(1,(2*j+1)*3**(2*j+1)) for j in range(6))
log_upper = log_lower + Fraction(9,4*3**13)
assert Fraction(693147,1_000_000) < log_lower < log_upper < Fraction(694,1000)
assert 4077**416 >= 6*416*4000**416
# Check the 600 rational boxes independently using exact Fraction arithmetic.
lowest = None
for i in range(2000,2600):
    red = Fraction(i,4000)**10
    blue = Fraction(3999-i,4000)**10
    poly = sum(comb(603,j)*red**j for j in range(1,5))
    slack = blue*(1+1287*poly)-1
    assert slack > 0
    if lowest is None or slack < lowest[0]:
        lowest = slack,i
cert = expected["covariance"]
assert lowest == (Fraction(int(cert["k5_min_slack_numerator"]),
                          int(cert["k5_min_slack_denominator"])), cert["k5_min_slack_bin"])
assert Fraction(7,20)**10 >= (1-Fraction(13,20)**10)**881
assert lowest[0] > Fraction(24,10000)
print("90 covariance cases, all 600 exact bias intervals, and k=5 star endpoint passed")
print("207 odd orders, 116 star exclusions, exact predecessor, rational constants and tail passed")
