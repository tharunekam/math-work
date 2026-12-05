"""Exact small-instance checks of the two-stage landmark predictor and split obstruction."""
import itertools
import json
import random
from collections import Counter
from pathlib import Path


def edge_families(n):
    triples = list(itertools.combinations(range(n), 3))
    if n <= 4:
        masks = range(1 << len(triples))
    else:
        rng = random.Random(390)
        masks = sorted({0, (1 << len(triples)) - 1, *rng.sample(range(1 << len(triples)), 48)})
    for mask in masks:
        yield {e for i, e in enumerate(triples) if mask >> i & 1}


def test_landmarks(n, count):
    v = tuple(range(n))
    samples = {k: tuple(itertools.product(v, repeat=k)) for k in (0, 1, 2)}
    for H in edge_families(n):
        count["hosts"] += 1
        def bit(a, b, c):
            return tuple(sorted((a, b, c))) in H

        for a, b in itertools.product(v, repeat=2):
            color = [int(bit(a, b, c)) for c in v]
            weights = [[int(bit(a, b, d)) + bit(a, c, d) + bit(b, c, d) for d in v] for c in v]
            degree = [sum(z != 2 for z in row) for row in weights]
            bad = sum(z + color[c] in (1, 4) for c, row in enumerate(weights) for z in row)
            for k in samples:
                total_force = 0
                total = Counter()
                high_miss = Counter()
                for s in samples[k]:
                    forced = [next((row[d] == 1 for d in s if row[d] != 2), None) for row in weights]
                    wrong = sum(z is not None and z != color[i] for i, z in enumerate(forced))
                    total_force += wrong
                    u = {i for i in v if forced[i] is None}
                    z0 = sum(color[i] == 0 for i in u)
                    z1 = len(u) - z0
                    for r in range(n+1):
                        missed = sum(degree[i] > r for i in u)
                        assert min(z0, z1) <= 2*r + missed
                        high_miss[r] += missed
                        count["pointwise_minority"] += 1
                    for l, auxiliary in samples.items():
                        fallback_loss = 0
                        for t in auxiliary:
                            prediction = next((color[j] for j in t if j in u), 0)
                            fallback_loss += sum(color[i] != prediction for i in u)
                            count["sample_pairs"] += 1
                        expected = z1
                        for length in range(l):
                            expected = 2*z0*z1*n**length + (n-len(u))*expected
                        assert expected == fallback_loss
                        assert (l+1)*fallback_loss <= ((l+1)*2*min(z0,z1)+n)*n**l
                        total[l] += wrong*n**l + fallback_loss
                        count["fallback_recurrences"] += 1
                assert total_force <= k * n**max(k-1, 0) * bad
                for r in range(n+1):
                    assert high_miss[r] <= n*(n-r)**k
                    for l in samples:
                        upper = ((l+1)*n**l*k*n**max(k-1,0)*bad
                            + ((l+1)*4*r+n)*n**(k+l)
                            + (l+1)*2*n**l*n*(n-r)**k)
                        assert (l+1)*total[l] <= upper
                        count["full_exact_numerators"] += 1


def test_split():
    vertices = tuple(range(1, 7))
    clique = {1, 2, 3, 4}
    def L(i, j):
        return i in clique and j in clique or j == 5 and i in (1, 2) or j == 6 and i in (3, 4)
    faces = list(itertools.combinations(vertices, 3))
    forced, free = {}, []
    for face in faces:
        n = sum(L(i,j) for i,j in itertools.combinations(face, 2))
        if n == 2:
            free.append(face)
        else:
            forced[face] = int(n == 1)
    assert len(free) == 8
    legal = 0
    deletion_witnesses = set()
    for vals in itertools.product((0, 1), repeat=len(free)):
        e = forced | dict(zip(free, vals))
        bad = [q for q in itertools.combinations(vertices, 4) if sum(e[t] for t in itertools.combinations(q, 3)) in (1,4)]
        legal += not bad
        for v in vertices:
            if all(v in q for q in bad):
                deletion_witnesses.add(v)
    assert legal == 0 and len(deletion_witnesses) == 6
    return {"consistent_link_assignments": 2**len(free), "globally_clean": legal,
            "proper_single_deletions_extendible": len(deletion_witnesses)}


def main():
    census = {}
    for n in range(1,6):
        counts = Counter()
        test_landmarks(n, counts)
        census[str(n)] = counts
    report = {"scope": "all simple triple systems on 1..4 labeled vertices; 50 deterministic masks on 5 vertices; k,l∈{0,1,2}; all r=0..n; fallback default zero",
        "by_vertices": census, "split_obstruction": test_split()}
    print(json.dumps(report, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
