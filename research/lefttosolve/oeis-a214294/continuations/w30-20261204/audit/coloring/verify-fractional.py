"""Check a rational fractional tiling, the q3443 conditions, and conflict triangles."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import product
from pathlib import Path
import json


def footprint(t):
    r, c, a, b = t
    assert 0 <= r <= 30 and 0 <= c <= 30 and a in (0, 2) and b in (0, 2)
    return {(r+a, c+j) for j in range(3)} | {(r+i, c+b) for i in range(3)}


def rot(t):
    r, c, a, b = t
    return (30-r, 30-c, 2-a, 2-b)


def verify(path, original_masks, lifted_masks):
    from hashlib import sha256
    masks = []
    for p, count, digest in [
        (original_masks, 33, '2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662'),
        (lifted_masks, 27, 'af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754'),
    ]:
        data = p.read_bytes()
        assert sha256(data).hexdigest() == digest
        sets = [set(map(tuple, cells)) for cells in json.loads(data)]
        assert len(sets) == count
        masks.extend(sets)
    raw = path.read_bytes()
    record = json.loads(raw)
    D = int(record['denominator'])
    assert D > 0
    board = set(product(range(33), repeat=2))
    holes = set(map(tuple, record['holes']))
    assert len(holes) == len(record['holes']) == 14 and holes <= board
    assert all(r != 16 and c != 16 for r, c in holes)
    counts = []
    hits = []
    for south, east in product((False, True), repeat=2):
        counts.append(sum((r > 16, c > 16) == (south, east) for r, c in holes))
        local = {(32-r if south else r, 32-c if east else c) for r, c in holes}
        hits.append(sum(bool(local & m) for m in masks))
    assert counts == [3,4,4,3] and hits == [60]*4
    tile_weight = {}
    weight_at = defaultdict(int)
    star = defaultdict(set)
    for r, c, a, b, numerator in record['half_turn_orbits']:
        t = (r,c,a,b)
        n = int(numerator)
        assert 0 < n <= D and t < rot(t)
        for v in [t,rot(t)]:
            assert v not in tile_weight
            tile_weight[v] = n
            f = footprint(v)
            assert len(f) == 5 and f <= board
            for p in f:
                star[p].add(v)
                weight_at[p] += n
    assert all(weight_at[p] == (0 if p in holes else D) for p in board)
    assert sum(tile_weight.values()) == 215*D
    adj = {v: set.union(*(star[p] for p in footprint(v))) - {v} for v in tile_weight}
    violation_count = 0
    max_sum = 0
    for u in sorted(tile_weight):
        for v in adj[u]:
            if v > u:
                for w in adj[v] & adj[u]:
                    if w > v:
                        total = tile_weight[u] + tile_weight[v] + tile_weight[w]
                        if total > D:
                            violation_count += 1
                            max_sum = max(max_sum, total)
    tri = ((5,9,2,2), (7,10,2,0), (7,11,0,0))
    f0, f1, f2 = map(footprint,tri)
    assert f0 & f1 and f0 & f2 and f1 & f2 and not f0 & f1 & f2
    assert sum(tile_weight[t] for t in tri) == max_sum > D
    print(json.dumps(dict(certificate_sha256=sha256(raw).hexdigest(), denominator=str(D),
                occupied=1089-len(holes), cover_multiplicity=D, tile_orbits=len(tile_weight)//2,
                total_fractional_tiles=215, quadrant_holes=counts, corner_masks_hit=hits,
                violated_conflict_triangles=violation_count, largest_triangle_numerator=str(max_sum)),
                sort_keys=True))


if __name__ == '__main__':
    p = ArgumentParser()
    for name in ('certificate','original_masks','lifted_masks'):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    verify(a.certificate, a.original_masks, a.lifted_masks)
