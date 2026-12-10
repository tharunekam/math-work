"""Independent vectorized check. Requires Python 3.10 or later and NumPy.
No external data files. The full-period bound remains a mathematical input.
"""
import json
from math import isqrt, lcm, gcd
from collections import Counter
import numpy as np

N = 137561852302875
L = 40000000000000000
SCALE = 4096

def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))

def order(p):
    return next(k for k in range(1, p) if pow(9, k, p) == 1)

orders = [order(p) for p in range(7, 9240, 4) if prime(p)]
assert len(orders) == 575
period = lcm(*orders)
assert period % N == 0 and N == 3**6 * 5**3 * 7**2 * 11 * 13 * 17 * 19 * 23 * 29
prime_groups = Counter()
for m in orders:
    if N % m:
        reduced = m // gcd(m, N)
        q = max(q for q in range(2, reduced+1) if reduced % q == 0 and prime(q))
        assert gcd(N // gcd(m, N), q) == 1 and reduced % q == 0
        prime_groups[q] += 1
assert len(prime_groups) == 222 and sum(prime_groups.values()) == 452

# The kernel is integer only. Each per-class bound is at most d+1.
# All vector sums are between -2L and 2L+2*max(q), safely in int64.
assert 2 * (L + max(prime_groups)) < (1 << 63)
grid = [0,1]
while grid[-1] < L:
    grid.append(min(L, grid[-1] + max(1, grid[-1] // SCALE)))
n = np.array(grid, dtype=np.int64)
lo = hi = n
trace = []
for q,k in sorted(prime_groups.items()):
    assert 0 < k < q
    d, r = np.divmod(n, q)
    j = np.searchsorted(n, d, side="right") - 1
    assert np.all(n[j] <= d) and np.all(d+1 <= n[j+1])
    def interpolate(x):
        return (np.maximum(lo[j], lo[j+1] - (n[j+1]-x)),
                np.minimum(hi[j+1], hi[j] + (x-n[j])))
    a,A = interpolate(d)
    b,B = interpolate(d+1)
    assert np.all((0 <= a) & (a <= A) & (A <= d))
    assert np.all((a <= b) & (b <= B) & (A <= B) & (B <= d+1))
    def several(h):
        long_min = np.maximum(0, r - (q-h))
        long_max = np.minimum(h, r)
        return (h*a + long_min*(b-a), h*A + long_max*(B-A))
    bad_min,bad_max = several(k)
    good_min,good_max = several(q-k)
    lo,hi = np.maximum(lo-bad_max, good_min), np.minimum(hi-bad_min, good_max)
    assert np.all((0 <= lo) & (lo <= hi) & (hi <= n))
    trace.append((q,k,int(lo[-1]),int(hi[-1])))
assert lo[-1] > 0
print(json.dumps(dict(N=N,L=L,width=N*L,scale=SCALE,grid=len(n),trace=trace)))
