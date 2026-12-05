"""Count the six reflection equations on the pinned 27-point sample-227 plane."""
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

folder = Path(__file__).resolve().parent

def pinned(name, blob):
    data = (folder / name).read_bytes()
    header = b"blob " + str(len(data)).encode() + b"\0"
    if hashlib.sha1(header + data).hexdigest() != blob:
        raise ValueError(f"Wrong Git object for {name}")
    return data

case = json.loads(pinned("rigid-bose-screen.json", "5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce"))["survivors"][227]
factors = pinned("k10-factorizations.txt", "f9b1dadfe373c8fd647d8b585bf8b5641dfd642f").decode().splitlines()
root = case["infinity"]
labels = [vertex for vertex in range(10) if vertex != root]

def point(vertex, level):
    row = labels.index(vertex)
    value = 0
    for digit in case["rows"][row]:
        value = 3 * value + digit
    return 3 * value + (case["phases"][row] + level) % 3

points = sorted(point(vertex, level) for vertex in labels for level in range(3))
assert len(set(points)) == 27
table = {(x, x): x for x in points}

def line(x, y, z):
    assert len({x, y, z}) == 3
    for a, b, c in itertools.permutations((x, y, z)):
        assert (a, b) not in table
        table[a, b] = c

for vertex in labels:
    line(*(point(vertex, level) for level in range(3)))
for matching in factors[case["factorization"]].split():
    pairs = [(int(matching[i]), int(matching[i+1])) for i in range(0, len(matching), 2)]
    opposite, = [b if a == root else a for a, b in pairs if root in (a, b)]
    for a, b in pairs:
        if root not in (a, b):
            for level in range(3):
                line(point(a, level), point(b, level), point(opposite, level + 1))
assert len(table) == 27**2
scores = Counter()
examples = {}
for a, b, c in itertools.permutations(points, 3):
    if table[a, b] == c:
        continue
    d, e, f = table[a, b], table[a, c], table[b, c]
    g, h, i = table[a, f], table[b, e], table[c, d]
    tests = [table[d, e] == g, table[d, f] == h, table[e, f] == i,
             table[b, g] == i, table[c, g] == h, table[a, h] == i]
    score = sum(tests)
    scores[score] += 1
    examples.setdefault(score, {"triangle": [a, b, c], "equations": tests})
assert sum(scores.values()) == 27*26*24
assert scores == {0: 15264, 1: 1440, 2: 144}
print(json.dumps({"sample": 227, "factorization": case["factorization"],
                  "distinguished_vertex": root, "ordered_noncollinear": sum(scores.values()),
                  "equations_satisfied_histogram": scores, "representatives": examples},
                 sort_keys=True, indent=2))
