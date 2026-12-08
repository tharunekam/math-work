"""Independently check the finite geometry and graph assertions of the published arrays."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json

root = Path(__file__).resolve().parent
models = json.loads((root / "models-10.json").read_text())
cores = json.loads((root / "critical-through-ten.json").read_text())

def geometry(lines):
    assert len(lines) == len(set(lines))
    assert all(0 < line < 4096 and 3 <= line.bit_count() <= 5 for line in lines)
    assert all((a & b).bit_count() <= 1 for a, b in combinations(lines, 2))
    assert sum(n * (n - 1) // 2 - 1 for n in map(int.bit_count,lines)) <= 23

def five_colorable(lines):
    """Partition the lines into at most five disjoint classes."""
    lines = sorted(lines, key=lambda a: sum(bool(a & b) for b in lines), reverse=True)
    def extend(i, occupied):
        if i == len(lines):
            return True
        line = lines[i]
        for old, mask in enumerate(occupied):
            if line & mask == 0:
                occupied[old] |= line
                if extend(i + 1, occupied):
                    return True
                occupied[old] = mask
        if len(occupied) < 5:
            occupied.append(line)
            if extend(i + 1, occupied):
                return True
            occupied.pop()
        return False
    return extend(0, [])

assert len(models) == len({tuple(row) for row in models}) == 5401
for lines in models:
    geometry(lines)
    assert len(lines) == 10 and set.union(*(set(i for i in range(12) if x >> i & 1) for x in lines)) == set(range(12))
    assert not five_colorable(lines)
histogram = Counter()
for lines in cores:
    geometry(lines)
    assert not five_colorable(lines)
    assert all(five_colorable(lines[:i] + lines[i+1:]) for i in range(len(lines)))
    degrees = [sum(bool(a & b) for b in lines) - 1 for a in lines]
    universal = degrees.count(len(lines) - 1)
    n = len(lines)
    assert ((n == 6 and universal == 6) or (n == 8 and universal == 3)
            or (n == 9 and universal == 2) or (n == 10 and (universal > 0 or set(degrees) == {7})))
    histogram[n,universal] += 1
assert len(cores) == len({tuple(row) for row in cores}) == 136
print(json.dumps({"ten_line_models":len(models), "minimal_cores":len(cores),
                  "universal_lines_by_core_size":{f"{n},{u}":v for (n,u),v in sorted(histogram.items())}}))
