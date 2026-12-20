"""Exact count of distinct products in 16 admitted anchor rows."""
from itertools import combinations
from math import lcm

L, B = 1350697, 1079521
A = range(1284, 1300)
assert all(a * 1039 < L for a in A)
assert B < L
assert all(L % x for x in range(2, 1300))
total = 0
for k in range(1, 17):
    for T in combinations(A, k):
        d = lcm(*T)
        total += (-1)**(k+1) * max(0, min(T)*B//d - L//d)
union = 0
for lo in range(L+1, 1299*B+1, 2_000_000):
    hi = min(lo+2_000_000, 1299*B+1)
    seen = bytearray(hi-lo)
    for a in A:
        start = (lo+a-1)//a*a
        end = min(hi-1, a*B)
        if start <= end:
            count = (end-start)//a+1
            seen[start-lo:end-lo+1:a] = b'\1'*count
    union += seen.count(1)
assert total == union == 17059407
assert union*1040 == 17741783280
print("inclusion-exclusion:", total, "segmented union:", union, "pairs:", union*1040)
