"""Verify the explicit 133-point incidence tables without invoking the generator or templates."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json, sys


def load(path, k, lower, upper):
    raw = path.read_bytes()
    rows = [tuple(map(int,row.split())) for row in raw.splitlines()]
    assert all(len(set(row)) == len(row) == k and all(lower <= p <= upper for p in row) for row in rows)
    rows = [tuple(sorted(row)) for row in rows]
    assert len(rows) == len(set(rows))
    return rows, sha256(raw).hexdigest()


def check(directory):
    directions, hd = load(directory/'directions.txt',6,1,66)
    ambient, ha = load(directory/'ambient-lines.txt',3,0,132)
    roots, hr = load(directory/'root-planes.txt',13,0,132)
    lifts, he = load(directory/'external-planes.txt',13,1,132)
    number = len(directions)
    assert len(roots) == number and len(lifts) == 4
    assert all(set(a).isdisjoint(b) for a,b in combinations(lifts,2))
    projected = [{(q + 1)//2 for q in row} for row in lifts]
    x, y = set(range(1,14)), set(range(14,27))
    assert projected == [x,x,y,y]
    proj_counts = []
    for section in [x,y]:
        intersections = [tuple(sorted(section.intersection(row))) for row in directions]
        stats = Counter(map(len,intersections))
        assert set(stats) <= {0,1,3} and stats[3] == 26
        secant_pairs = [pair for z in intersections if len(z)==3 for pair in combinations(z,2)]
        assert sorted(secant_pairs) == list(combinations(sorted(section),2))
        proj_counts.append(dict(sorted(stats.items())))
    assert all(not(len(x.intersection(b))==len(y.intersection(b))==3) for b in directions)
    covered = [pair for b in directions for pair in combinations(b,2)]
    assert len(set(covered)) == len(covered) == 15*number
    assert {frozenset(row) for row in roots} == {frozenset([0]+[p for d in b for p in (2*d-1,2*d)]) for b in directions}
    triples = set(ambient)
    third = {}
    for row in ambient:
        for a,b in combinations(row,2):
            assert (a,b) not in third
            third[a,b] = next(p for p in row if p!=a and p!=b)
    assert len(third) == 3*len(ambient) and len(ambient) == 66+20*number
    for d in range(1,67):
        assert (0,2*d-1,2*d) in triples
    hulls = 0
    parallels = 0
    for plane in roots + lifts:
        as_set = set(plane)
        inner = [row for row in combinations(plane,3) if row in triples]
        assert len(inner)==26
        assert all(third[pair] in as_set for pair in combinations(plane,2))
        for triangle in combinations(plane,3):
            if triangle in triples:
                continue
            closure = set(triangle)
            while True:
                expanded = closure | {third[pair] for pair in combinations(sorted(closure),2)}
                if expanded == closure:
                    break
                closure = expanded
            assert closure == as_set
            hulls += 1
        for line in inner:
            for p in as_set - set(line):
                assert sum(p in b and not set(b).intersection(line) for b in inner) == 3
                parallels += 1
    intersections = Counter()
    for a,b in combinations(roots+lifts,2):
        overlap = tuple(sorted(set(a).intersection(b)))
        assert len(overlap) in {0,1,3} and (len(overlap)!=3 or overlap in triples)
        intersections[len(overlap)] += 1
    signatures = []
    for row,section in zip(lifts,projected):
        signatures.append(''.join(str(int(2*d in row)) for d in sorted(section)))
    return {'directions':66,'direction_blocks':number, 'direction_pairs_covered':len(covered),
            'direction_pairs_uncovered':2145-len(covered),'projection_intersection_histograms':proj_counts,
            'signs_in_ascending_direction_order':signatures,'ambient_points':133,'ambient_triples':len(ambient),
            'ambient_pairs_covered':len(third),'ambient_pairs_uncovered':8778-len(third),'repeated_pairs':0,
            'closed_root_planes':len(roots),'pairwise_disjoint_external_planes':4,
            'plane_pair_intersection_counts':dict(sorted(intersections.items())),
            'noncollinear_triangle_hulls_verified':hulls,'line_and_outside_point_parallel_counts_verified':parallels,
            'hashes':{'directions':hd,'ambient_lines':ha,'root_planes':hr,'external_planes':he}}


if __name__=='__main__':
    print(json.dumps(check(Path(sys.argv[1])),indent=2))
