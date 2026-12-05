"""Independent checks for the decimal divisibility step and fixed examples.

Pass W53's inversion directory to replay its separately published exact decision.
"""
from pathlib import Path
import sys

def signed_values(value):
    sums = {0}
    for pos, char in enumerate(reversed(str(value))):
        digit = int(char) * 10**pos
        sums = {p + step for p in sums for step in (-digit, digit)}
    return sums

for q in range(10000):
    assert all((s % 20 == 0) == (q % 20 == 0) for s in signed_values(q))
print('10,000 decimal packets and every sign choice agree on divisibility by 20.')

def target(exponents):
    vals = [0] * (1 + 2*max(exponents))
    for i in exponents:
        vals[i] += 1
        for j in exponents:
            vals[i+j] += 2
    return vals

for mask in range(1,2**14):
    exponents = [i+1 for i in range(14) if mask >> i & 1]
    if len(exponents) < 2:
        continue
    q = target(exponents)
    mid, d = sum(exponents[-2:]), 2*exponents[-1]
    assert q[d] % 20 != 0 and q[mid] % 20 != 0 and d//2 < mid < d
print('All 16,369 multi-exponent subsets of {1,...,14} pass both obstruction tests.')

if len(sys.argv) > 1:
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    from fixed_output import decide
    checks = [[0,0,4,3,2], [0,0,25,5,25], [0,0,2,3,5], [0,0,15,2,4],
              target([1]),target([1,2]),target([1,2,3]),target([1,3])]
    for q in checks:
        assert not decide(q)['infinite'], q
    print('W53 exact signed-square solver independently returned empty in all eight controls.')
