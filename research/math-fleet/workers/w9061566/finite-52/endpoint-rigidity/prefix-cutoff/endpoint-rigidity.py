"""Enumerate the low-loss orderings of seven distinct sums."""
from collections import Counter
from itertools import combinations
import json


def low_profiles():
    states = [((), 0, ())]
    for _ in range(7):
        nxt = []
        for lengths, cost, counts in states:
            corners = [i for i in range(len(lengths))
                       if i == 0 or lengths[i - 1] >= lengths[i] + 2]
            diagonal_ok = not lengths or lengths[-1] >= 2
            for size in range(min(3, len(corners)) + 1):
                for subset in combinations(corners, size):
                    for diagonal in range(1 + int(diagonal_ok)):
                        r = 2 * size + diagonal
                        extra = 6 * r + 7 * (r % 2) - r * r
                        if not r or cost + extra > 60:
                            continue
                        cells = list(lengths)
                        for i in subset:
                            cells[i] += 1
                        if diagonal:
                            cells.append(1)
                        nxt.append((tuple(cells), cost + extra, counts + (r,)))
        states = nxt
    return sorted((cost, counts) for _, cost, counts in states)


profiles = low_profiles()
assert profiles == [
    (56, (1,2,3,4,5,6,6)), (56, (1,2,3,4,5,6,7)),
    (60, (1,2,1,2,4,5,6)), (60, (1,2,2,1,4,5,6)),
    (60, (1,2,2,2,2,2,2))]
chosen = list(range(7))
steps = []
for s in range(7,19):
    old = sum(x+y == s for x in chosen for y in chosen)
    permit = [pick for pick in [0,1] if old+2*pick in [0,6,7]]
    steps.append([s,old,permit])
    if s < 18:
        assert len(permit) == 1
        if permit[0]:
            chosen.append(s)
    else:
        assert permit == []
attaining = [0,1,2,3,4,5,6,8,10,12,15]
r = Counter(x+y for x in attaining for y in attaining)
assert max(r.values()) == 7
v = [r[s] for s in sorted(r)[:19]]
assert sum(6*t + 7*(t%2)-t*t for t in v) == 64
print(json.dumps({'profiles': profiles, 'forced_steps': steps, 'attaining': attaining,
                  'first19_counts': v, 'minimum': 64}, indent=2))
