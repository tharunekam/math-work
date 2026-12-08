"""Rebuild every pair completion and replay the coloring and each single deletion."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json

base = Path(__file__).resolve().parent
models, paints, critical = (json.loads((base/p).read_text()) for p in ('models-11.json','colors-11.json','cores-11.json'))
assert len(models) == len(paints) == len({tuple(x) for x in models}) == 2494
assert len(critical) == len({tuple(x) for x in critical}) == 88
critical = set(map(tuple, critical))

def five(lines):
    """Unlabeled partition recursion, ordered by static graph degree."""
    lines = sorted(lines, key=lambda a: sum(bool(a&b) for b in lines), reverse=True)
    def lanes(i, bins):
        if i == len(lines):
            return True
        m = lines[i]
        for j,b in enumerate(bins):
            if m & b == 0:
                bins[j] = m | b
                if lanes(i+1,bins):
                    return True
                bins[j] = b
        if len(bins) < 5:
            bins.append(m)
            if lanes(i+1,bins):
                return True
            bins.pop()
        return False
    return lanes(0,[])

color_counts = Counter()
profiles = Counter()
for row, colors in zip(models,paints):
    assert len(row) == len(set(row)) == 11
    assert all(m.bit_count() == 3 and 0 < m < 4096 for m in row)
    assert all((a & b).bit_count() <= 1 for a,b in combinations(row,2))
    assert all(any(m & (1<<i) for m in row) for i in range(12))
    pairs = [(1<<i) + (1<<j) for i,j in combinations(range(13),2)]
    lines = sorted(row + [p for p in pairs if not any(p & m == p for m in row)])
    assert len(lines) == len(colors) == 56 and all(type(c) is int and 0<=c<13 for c in colors)
    groups = [0]*13
    for m,c in zip(lines,colors):
        assert groups[c] & m == 0
        groups[c] |= m
    color_counts[len(set(colors))]+=1
    assert not five(row)
    is_critical = all(five(row[:i]+row[i+1:]) for i in range(len(row)))
    assert is_critical == (tuple(row) in critical)
    if is_critical:
        deg=tuple(sorted(sum(bool(a&b) for b in row)-1 for a in row))
        profiles[deg] += 1
print(json.dumps({"rows":len(models), "minimal":len(critical), "block_assignments":56*len(models),
                  "color_counts":dict(sorted(color_counts.items())), "minimal_degree_sequences":
                  {','.join(map(str,seq)):n for seq,n in sorted(profiles.items())}}))
