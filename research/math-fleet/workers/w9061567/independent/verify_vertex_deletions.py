from itertools import combinations
from pathlib import Path
import json

PINS = (
    (6, 7, 8, 1), (7, 8, 9, 1), (5, 6, 7, 0), (8, 9, 10, 0),
    (2, 3, 4, 0), (11, 12, 13, 1), (7, 8, 10, 0), (4, 5, 6, 1),
)

def check_witness(record):
    omitted = record["omitted"]
    points = tuple(v for v in range(16) if v != omitted)
    triples = list(combinations(points, 3))
    bits = f'{int(record["triple_signs_hex"], 16):0{len(triples)}b}'
    assert len(bits) == len(triples) == 455
    color = dict(zip(triples, map(int, bits)))

    for a, b, c, sign in PINS:
        if omitted not in (a, b, c):
            assert color[a, b, c] == sign
    for quad in combinations(points, 4):
        x, y, z, t = (color[q] for q in combinations(quad, 3))
        assert (x == y == z) or (x == y and z == t) or (y == z == t)

    def monochromatic(subset, sign):
        return all(color[t] == sign for t in combinations(subset, 3))

    five = tuple(record["false_five"])
    assert len(five) == 5 and tuple(sorted(set(five))) == five
    assert set(five).issubset(points) and monochromatic(five, 0)
    for size, excluded_sign in ((5, 1), (6, 0)):
        assert not any(monochromatic(s, excluded_sign) for s in combinations(points, size))

    def endpoint_pairs(size, sign):
        return {
            (s[0], s[-1]) for s in combinations(points, size)
            if all(color[s[i:i + 3]] == sign for i in range(size - 2))
        }

    for false_size, true_size in ((4, 4), (5, 3)):
        assert endpoint_pairs(false_size, 0).isdisjoint(endpoint_pairs(true_size, 1))

if __name__ == "__main__":
    records = json.loads(Path(__file__).with_name("vertex_deletions.json").read_text())
    assert sorted(r["omitted"] for r in records) == list(range(16))
    for witness in records:
        check_witness(witness)
    print(f"All {len(records)} vertex-deletion witnesses passed direct enumeration.")
