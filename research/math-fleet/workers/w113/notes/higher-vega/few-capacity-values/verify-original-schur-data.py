"""Reconstruct the signed integral matrix from the stated original physical chart."""
from pathlib import Path
import json

chart = json.loads(Path(__file__).with_name("physical-schur-chart-24542.json").read_text())
sites, rays, steps = chart["sites"], chart["rays"], chart["portfolio_terms"]
assert chart["mask"] == sum(1 << i for i in sites) == 24542
assert chart["root"] == 7 and chart["route"] == [7, 54, 49, 1, 9]

def adjacent(i, j):
    if i > j:
        return adjacent(j, i)
    if i == j:
        return False
    if j < 8:
        return 3 <= j - i <= 5
    if i < 8:
        return j < 14 and (j - 8) % 3 == i // 3
    if j < 14:
        return j - i in (1, 5)
    return (i - 8) % 2 == j - 14 if i < 14 else i == 14 and j == 15

edges = [(i, j) for i in range(len(sites)) for j in range(i + 1, len(sites)) if adjacent(sites[i], sites[j])]
assert list(map(tuple, chart["edges"])) == edges
masses = list(map(sum, rays))
assert all(len(v) == 12 and min(v) >= 0 for v in rays) and all(masses)
assert masses == chart["ray_masses"]
weights = [int(t["weight"]) for t in steps]
assert min(weights) > 0 and sum(weights) == int(chart["weight_sum"])
halves = []
for step in steps:
    assert step["kind"] == "physical" and len(step["endpoint"]) == len(rays)
    chosen = []
    for v, code in zip(rays, step["endpoint"]):
        mask, pivot = divmod(code, 13)
        assert 0 <= mask < (1 << 12) and (pivot == 12 or not (mask & (1 << pivot)))
        y = [2 * x if mask & (1 << i) else 0 for i, x in enumerate(v)]
        if pivot < 12:
            y[pivot] = sum(v) - sum(y)
        assert all(0 <= a <= 2 * b for a, b in zip(y, v)) and sum(y) == sum(v)
        chosen.append(y)
    halves.append(chosen)
def polarization(u, v):
    return sum(u[i] * v[j] + u[j] * v[i] for i, j in edges)
computed = [[4 * sum(weights) * masses[i] * masses[j] - 25 * sum(w * polarization(h[i], h[j]) for w, h in zip(weights, halves))
             for j in range(i + 1)] for i in range(len(rays))]
assert computed == [list(map(int, row)) for row in chart["gap_lower_triangle"]]
assert sum(x < 0 for row in computed for x in row[:-1]) == chart["original_negative_pairs"] == 9
print(json.dumps({"sites": len(sites), "edges": len(edges), "rays": len(rays), "endpoint_vectors": len(halves) * len(rays),
                  "mixed_and_diagonal_controls": sum(map(len, computed)), "negative_mixed_controls": 9, "integer_weight_sum": str(sum(weights))}))
