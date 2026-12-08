from itertools import product
from math import isqrt

N = 6_009_713_500_803_843_031
PRIMES = [3, 7, 11, 19, 23, 31, 67, 79, 167, 383]
assert N == 1 + 25 + 2_451_471_701**2 + 98**2
assert N % 8 == 7 and N % 81 == 70
assert 36 + 4 * 25**13 <= N < 25**14
assert 9**20 > N and 9**19 <= N
for p in PRIMES:
    assert p % 4 == 3 and all(p % i for i in range(2, isqrt(p) + 1))
d_set = {d for d in range(14) if not d%3 or d%27 in {4,13}}
assert d_set == {0,3,4,6,9,12,13}
checked = 0
for a,b,c,d in product(range(2),range(20),range(2),sorted(d_set)):
    m = N - 4**a * 9**b - 4**c * 25**d
    if m < 0:
        continue
    assert (m%8 == 7 or m%27 == 0 and m%81 != 0
            or any(m%p == 0 and m%(p*p) != 0 for p in PRIMES))
    checked += 1
print(f"Checked all {checked} size-feasible exponent tuples in the forbidden classes.")
