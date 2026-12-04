"""Independent small-universe oracle for the ordered prefix search."""
import itertools
import subprocess
from pathlib import Path

base = Path(__file__).resolve().parent

def distinct_sums(values):
    sums = {0}
    for value in values:
        shifted = {s + value for s in sums}
        if shifted.intersection(sums):
            return False
        sums.update(shifted)
    return True

def max_dimension_five_subset(n):
    blocked = bytearray(1 << n)
    for t in itertools.combinations(range(n), 6):
        if distinct_sums(2*j + 1 for j in t):
            blocked[sum(1 << j for j in t)] = 1
    block = 1
    for j in range(n):
        for start in range(0, len(blocked), 2 * block):
            for i in range(start, start + block):
                blocked[i + block] |= blocked[i]
        block *= 2
    return max(s.bit_count() for s, bad in enumerate(blocked) if not bad)

for n in (12, 16, 20):
    best = max_dimension_five_subset(n)
    for target in (best, best + 1):
        if target > n:
            continue
        out = subprocess.check_output([base / "odd_search", str(n), str(target)], text=True)
        assert f"found={int(target==best)} " in out
    print(f"n={n}, odd upper endpoint={2*n-1}, independently verified maximum={best}")

w = (1,3,5,7,9,11,13,15,17,19,21,23,27,29)
for k in (5,6):
    subsets = list(itertools.combinations(w,k))
    total = sum(distinct_sums(t) for t in subsets)
    print(f"14-element odd witness, k={k}, dissociated={total}, checked={len(subsets)}")
    assert total == {5:508,6:0}[k]
