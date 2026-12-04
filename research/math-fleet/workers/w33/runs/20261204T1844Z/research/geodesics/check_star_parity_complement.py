"""Independent exhaustive checks of exact one-parity gauge exchanges.

No solver or external package is used. Finite enumeration is not a claim
of an asymptotic defect estimate.
"""
from itertools import combinations, product
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import time

ROOT = Path(__file__).resolve().parent


def direct_local(a, b, x, y):
    return not all(tuple(z ^ x for z in a) + tuple(z ^ y for z in b))


def clause_local(a, b, x, y):
    if a == (0, 0) and b == (0, 0):
        return not (x and y)
    if a == (1, 1) and b == (0, 0):
        return not y or x
    if a == (0, 0) and b == (1, 1):
        return not x or y
    return True


def check_local():
    one_parity = 0
    full_gauge = 0
    even_forbidden = 0
    for bits in product(range(2), repeat=4):
        if all(bits):
            continue
        a, b = bits[:2], bits[2:]
        for x, y in product(range(2), repeat=2):
            assert bool(clause_local(a, b, x, y)) == direct_local(a, b, x, y)
            one_parity += 1
        forbidden = 0
        for xa, xb, xu, xw in product(range(2), repeat=4):
            new = (a[0] ^ xa ^ xu, a[1] ^ xa ^ xw,
                   b[0] ^ xb ^ xu, b[1] ^ xb ^ xw)
            forbidden += all(new)
            full_gauge += 1
        assert forbidden == (0 if sum(bits) % 2 else 2)
        even_forbidden += forbidden
    return {"one_parity_face_cases": one_parity,
            "full_gauge_face_cases": full_gauge,
            "even_face_forbidden_assignments": even_forbidden}


def check_cube(n=3):
    N = 1 << n
    edges = [(v, v ^ (1 << i)) for v in range(N)
             for i in range(n) if not (v >> i) & 1]
    index = {e: j for j, e in enumerate(edges)}
    def edge(u, v):
        return index[min(u, v), max(u, v)]
    faces = []
    for i, j in combinations(range(n), 2):
        for v in range(N):
            if v & ((1 << i) | (1 << j)):
                continue
            corners = (v, v ^ (1 << i), v ^ (1 << j),
                       v ^ (1 << i) ^ (1 << j))
            face_edges = tuple(edge(corners[a], corners[b])
                               for a, b in ((0, 1), (0, 2), (1, 3), (2, 3)))
            faces.append((corners, face_edges))
    parity = [[v for v in range(N) if v.bit_count() % 2 == p]
              for p in range(2)]

    def present(mask, u, v):
        return (mask >> edge(u, v)) & 1
    def square_free(mask):
        return all(not all((mask >> e) & 1 for e in es) for _, es in faces)
    def degrees(mask):
        ds = [0] * N
        for e, (u, v) in enumerate(edges):
            if (mask >> e) & 1:
                ds[u] += 1
                ds[v] += 1
        return ds
    def constraints(mask, centers):
        center_set = set(centers)
        arcs, zeros = [], []
        for corners, _ in faces:
            a, b = [v for v in corners if v in center_set]
            u, w = [v for v in corners if v not in center_set]
            A = present(mask, a, u) + present(mask, a, w)
            B = present(mask, b, u) + present(mask, b, w)
            if A == B == 0:
                zeros.append((a, b))
            if A == 2 and B == 0:
                arcs.append((b, a))
            if A == 0 and B == 2:
                arcs.append((a, b))
        return arcs, zeros

    records = []
    legal_cases = 0
    tested_cases = 0
    for mask in range(1 << len(edges)):
        if not square_free(mask):
            continue
        d = degrees(mask)
        h = [2 * x - n for x in d]
        m = mask.bit_count()
        energy = sum(x*x for x in d)
        records.append((mask, m, energy))
        for p in range(2):
            centers = parity[p]
            arcs, zeros = constraints(mask, centers)
            for selected in range(1 << len(centers)):
                X = {v for j, v in enumerate(centers) if (selected >> j) & 1}
                legal = (all(b not in X or a in X for b, a in arcs)
                         and all(not (a in X and b in X) for a, b in zeros))
                new = mask
                for e, (u, v) in enumerate(edges):
                    if u in X or v in X:
                        new ^= 1 << e
                assert legal == square_free(new)
                new_d = degrees(new)
                G = new.bit_count() - m
                assert G == -sum(h[v] for v in X)
                delta = {u: new_d[u] - d[u] for u in parity[1-p]}
                assert sum(delta.values()) == G
                quadratic = sum(h[u]*delta[u] + delta[u]**2 for u in delta)
                assert sum(x*x for x in new_d) - energy == 2*n*G + quadratic
                new_h = [2*x-n for x in new_d]
                assert sum(x*x for x in new_h)-sum(x*x for x in h) == 4*quadratic
                tested_cases += 1
                legal_cases += legal

    max_edges = max(m for _, m, _ in records)
    min_energy = min(E for _, m, E in records if m == max_edges)
    edge_max_graphs = [(mask, E) for mask, m, E in records if m == max_edges]
    extremal_inequalities = 0
    for mask, energy in edge_max_graphs:
        d = degrees(mask)
        h = [2*x-n for x in d]
        for p in range(2):
            centers = parity[p]
            arcs, zeros = constraints(mask, centers)
            for selected in range(1 << len(centers)):
                X = {v for j, v in enumerate(centers) if (selected >> j) & 1}
                if not (all(b not in X or a in X for b, a in arcs)
                        and all(not (a in X and b in X) for a, b in zeros)):
                    continue
                hsum = sum(h[v] for v in X)
                assert hsum >= 0
                if hsum == 0 and energy == min_energy:
                    new = mask
                    for e, (u, v) in enumerate(edges):
                        if u in X or v in X:
                            new ^= 1 << e
                    new_d = degrees(new)
                    delta = {u: new_d[u]-d[u] for u in parity[1-p]}
                    assert sum(h[u]*delta[u]+delta[u]**2 for u in delta) >= 0
                extremal_inequalities += 1
    return {"dimension": n, "square_free_graphs": len(records),
            "parity_flip_cases": tested_cases, "legal_parity_flip_cases": legal_cases,
            "maximum_edges": max_edges, "minimum_energy_at_maximum_edges": min_energy,
            "edge_maximum_graphs": len(edge_max_graphs),
            "extremal_inequality_cases": extremal_inequalities}


if __name__ == "__main__":
    start = time.monotonic()
    result = {"status": "PASS", "checked_at_utc": datetime.now(timezone.utc).isoformat(),
              "scope": "Finite exact truth tables and exhaustive Q3 checks; no asymptotic claim.",
              "local": check_local(), "cube": check_cube()}
    result["seconds"] = time.monotonic()-start
    result["script_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result["note_sha256"] = hashlib.sha256((ROOT/"STAR_PARITY_COMPLEMENT_EXCHANGE.md").read_bytes()).hexdigest()
    (ROOT/"star-parity-complement-checks.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))
