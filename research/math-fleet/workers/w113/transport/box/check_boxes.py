"""Check endpoint transfer and fixed-mass minima on every tested box and simple graph."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json


def verify():
    totals = Counter()
    relation = Counter()
    representation = Counter()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            edges = [edge for bit, edge in enumerate(pairs) if bits >> bit & 1]
            totals["graphs"] += 1

            def energy(x):
                return 2 * sum(x[u] * x[v] for u, v in edges)

            for w in product((0, 2, 3), repeat=n):
                totals["graph_boxes"] += 1
                minimum = {}
                endpoint_minimum = {}
                for x in product(*(range(wi + 1) for wi in w)):
                    totals["input_vectors"] += 1
                    g = list(x)
                    initial = energy(g)
                    mass = sum(g)
                    interior = [i for i in range(n) if 0 < g[i] < w[i]]
                    minimum[mass] = min(minimum.get(mass, initial), initial)
                    if len(interior) <= 1:
                        endpoint_minimum[mass] = min(endpoint_minimum.get(mass, initial), initial)
                    while len(interior) > 1:
                        u, v = interior[:2]
                        d = [0] * n
                        for a, b in edges:
                            d[a] += g[b]
                            d[b] += g[a]
                        if d[u] > d[v]:
                            u, v = v, u
                        q = min(w[u] - g[u], g[v])
                        before = energy(g)
                        K = int((min(u, v), max(u, v)) in edges)
                        difference = 2 * q * (d[u] - d[v]) - 2 * K * q * q
                        g[u] += q
                        g[v] -= q
                        after = energy(g)
                        nxt = [i for i in range(n) if 0 < g[i] < w[i]]
                        assert q > 0 and sum(g) == mass and all(0 <= z <= cap for z, cap in zip(g, w))
                        assert after - before == difference and after <= before
                        assert set(nxt) < set(interior)
                        relation[(bool(K), before > after)] += 1
                        totals["transfers"] += 1
                        interior = nxt
                    assert energy(g) <= initial and sum(g) == mass
                    if n:
                        p = interior[0] if interior else 0
                        full = {i for i in range(n) if i != p and g[i] > 0}
                        residue = mass - sum(w[i] for i in full)
                        model = [residue if i == p else w[i] if i in full else 0 for i in range(n)]
                        assert p not in full and all(w[i] > 0 for i in full)
                        assert 0 <= residue <= w[p] and model == g
                        representation["realizations"] += 1
                        representation["with_zero_capacity"] += 0 in w
                        representation["integral_endpoints"] += not interior
                        representation["strictly_fractional_pivots"] += bool(interior)
                        representation["zero_mass"] += mass == 0
                        representation["full_mass"] += mass == sum(w)
                assert minimum == endpoint_minimum
                totals["fixed_mass_minima"] += len(minimum)
    print(json.dumps({
        "box_endpoint_source_sha256": sha256(Path(__file__).with_name("BoxEndpoint.lean").read_bytes()).hexdigest(),
        "box_policy_source_sha256": sha256(Path(__file__).with_name("BoxPolicy.lean").read_bytes()).hexdigest(),
        "policy_counts": dict(representation),
        "canonical_shift": "OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1.quad_shift_le",
        "canonical_source_sha256": "42bb19617e0b30b6ae2ff801969fccc22b39ec055e804e52c8983607510eedbb",
        "vertices": list(range(5)),
        "capacities": [0, 2, 3],
        "coordinates": "all integers between zero and each corresponding capacity",
        "graphs": "every labeled simple graph on each finite vertex set",
        "counts": dict(totals),
        "steps": [{"adjacent": a, "strictly_decreased": b, "count": c}
                  for (a, b), c in sorted(relation.items())],
        "verified": True
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    verify()
