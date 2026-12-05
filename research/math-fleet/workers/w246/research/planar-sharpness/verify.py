"""Check all sixteen ordered point-deletion witnesses using integer determinants."""
from itertools import combinations
import json
from pathlib import Path

PINS = [(6, 7, 8, True), (6, 7, 9, True), (6, 8, 9, False),
        (7, 8, 9, False), (4, 5, 6, True), (9, 10, 11, False),
        (11, 12, 13, True), (2, 3, 4, False)]


def check(record):
    points = record["points"]
    assert len(points) == 15
    assert all(len(p) == 2 and all(type(t) is int for t in p) for p in points)
    assert all(p[0] < q[0] for p, q in zip(points, points[1:]))

    def orient(a, b, c):
        p, q, r = (points[j] for j in (a, b, c))
        z = (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])
        assert z != 0
        return z > 0

    vertices = range(15)
    signs = {t: orient(*t) for t in combinations(vertices, 3)}
    for hole in record["holes"]:
        for *triple, truth in PINS:
            if hole not in triple:
                mapped = tuple(t - (t > hole) for t in triple)
                assert signs[mapped] == truth
    for four in combinations(vertices, 4):
        packet = [signs[t] for t in combinations(four, 3)]
        assert sum(a != b for a, b in zip(packet, packet[1:])) <= 1

    def mono(s, truth):
        return all(signs[t] == truth for t in combinations(s, 3))

    fives = list(combinations(vertices, 5))
    assert not any(mono(s, True) for s in fives)
    negative = [s for s in fives if mono(s, False)]
    assert len(negative) == record["negative_fives"] and negative
    assert list(negative[0]) == record["one_negative_five"]
    ends = set()
    for length in (3, 4, 5):
        for chain in combinations(vertices, length):
            consecutive = [signs[t] for t in zip(chain, chain[1:], chain[2:])]
            if all(v == consecutive[0] for v in consecutive):
                ends.add((chain[0], chain[-1], length, consecutive[0]))
    for lo, hi in combinations(vertices, 2):
        for low, high in [(4, 4), (5, 3)]:
            assert (lo, hi, low, False) not in ends or (lo, hi, high, True) not in ends

    def interior(p, a, b, c):
        return orient(a, b, p) == orient(b, c, p) == orient(c, a, p)

    sixes = list(combinations(vertices, 6))
    for six in sixes:
        assert not mono(six, False)
        assert any(interior(p, *t) for p in six for t in combinations([i for i in six if i != p], 3))
    assert (len(signs), len(sixes)) == (455, 5005)
    return len(negative)


if __name__ == "__main__":
    records = json.loads(Path(__file__).with_name("three-families.json").read_text())
    assert sorted(h for r in records for h in r["holes"]) == list(range(16))
    print([(r["holes"], check(r)) for r in records])
