"""Finite exact illustration, not a Lean certificate."""
from itertools import combinations
from collections import Counter
from functools import lru_cache

n = 17
sq = {a*a % 17 for a in range(1, 17)}
full = (1 << n) - 1
def red(u, v):
    return (u-v) % 17 in sq

for s in (2, 3, 4):
    rr = [sum(1 << v for v in t) for t in combinations(range(n), s)
          if all(red(u, v) for u, v in combinations(t, 2))]
    bb = [sum(1 << v for v in t) for t in combinations(range(n), s)
          if all(not red(u, v) for u, v in combinations(t, 2))]
    print("s", s, "red", len(rr), "blue", len(bb))
    if s == 4:
        assert not rr and not bb
        continue
    @lru_cache(None)
    def best_blue(mask):
        bad = next((t for t in bb if mask & t == t), 0)
        if bad == 0:
            return mask.bit_count()
        return max(best_blue(mask ^ (1 << v)) for v in range(n) if bad >> v & 1)
    maxkeep = -1
    example = None
    for a in range(full+1):
        if any(a & t == t for t in rr):
            continue
        kept = a.bit_count()+best_blue(full ^ a)
        if kept > maxkeep:
            maxkeep = kept
            example = a
    print("tau", n-maxkeep, "maxkeep", maxkeep, "example red set mask", example)
    print("local red/blue s-clique count histogram",
          Counter((sum(t >> v & 1 for t in rr), sum(t >> v & 1 for t in bb))
                  for v in range(n)))
    assert n-maxkeep == {2: 11, 3: 1}[s]
