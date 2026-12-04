"""Recompute the integer envelope parameters and finite cutoff examples independently."""
import json, math
from pathlib import Path

def peak_table(power):
    table = {}
    for prime in range(2, 2**power):
        if any(prime % d == 0 for d in range(2, math.isqrt(prime) + 1)):
            continue
        exponent = 0
        while (exponent+2)**power > prime*(exponent+1)**power:
            exponent += 1
        table[prime] = exponent
    return table

def last_necessary_shift(n, power, divisor_count, peak_number, q=1, tau_q=1):
    # The left side is increasing, while the right side is decreasing.
    lo, hi = 0, n+1
    while lo+1 < hi:
        k=(lo+hi)//2
        if ((k+3)*tau_q)**power*peak_number <= divisor_count**power * (n-k)*q:
            lo=k
        else:
            hi=k
    return lo

t = peak_table(7)
D = math.prod(a+1 for a in t.values())
P = math.prod(p**a for p,a in t.items())
assert D == 434865438720
assert P == 247899128073275948560051200231228551175691632580942972608000
assert (1423**7)*P < D**7 <= (1424**7)*P
assert 139**6*256 <= 39**6*9**6
n = 10**24
print(json.dumps({'scope':'Independent integer replay; not a Lean kernel receipt.', 'power':7,
  'exponents':t, 'peakNumber':P, 'peakDivisors':D,
  'examples':{str(n):{'sixth_uniform':last_necessary_shift(n,6,139,1),
    'sixth_for_predecessor_coprime_to_256':last_necessary_shift(n,6,139,1,256,9),
    'sixth_for_predecessor_coprime_to_30':last_necessary_shift(n,6,139,1,2**8*3**4*5**3,9*5*4),
    'seventh_all':last_necessary_shift(n,7,D,P)},
    str(10**60):{'sixth_uniform':last_necessary_shift(10**60,6,139,1),
    'seventh_all':last_necessary_shift(10**60,7,D,P)}}},indent=2))
