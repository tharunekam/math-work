"""Exact original physical half replay for all four index-three degree polytopes."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from independent_projective_degree import original, inverse_entry


def audit(data):
    n = data["index"]
    cut = data["missing"]
    assert n == 3 and cut in ([], [5], [15], [5, 15])
    live = [j for j in range(16) if j not in cut]
    vertices = range(len(live))
    D = [[inverse_entry(n, j, k) - sum(inverse_entry(n, j, h) * inverse_entry(n, h, k)
                                      for h in cut) for k in live] for j in live]
    A = [[original(n, j, k) for k in live] for j in live]
    pairs = [(j, k) for j in vertices for k in range(j) if D[j][k] < 0]
    assert len(pairs) == 2 - len(cut)
    rays = [[(j, 1), (k, 1)] for j, k in pairs]
    for j in vertices:
        if any(j in p for p in pairs):
            continue
        choices = []
        for u, v in pairs:
            options = [None]
            if D[u][j] > 0:
                options.append((v, D[u][j]))
            if D[v][j] > 0:
                options.append((u, D[v][j]))
            choices.append(options)
        rays.extend([[(j, 1)] + [p for p in supplement if p is not None]
                     for supplement in product(*choices)])
    w = [[sum(D[k][j] * amount for j, amount in ray) for k in vertices] for ray in rays]
    norms = [sum(row) for row in w]
    for total, row in zip(norms, w):
        assert min(row) >= 0 and all(3 * sum(x*y for x, y in zip(a, row)) >= total for a in A)
    controls = [[0] * (j+1) for j in range(len(w))]
    N = sum(count for count, _ in data["mixture"])
    for count, order in data["mixture"]:
        assert type(count) is int and count > 0 and sorted(order) == list(vertices)
        halves = []
        for total, row in zip(norms, w):
            left, half = total, [0] * len(live)
            for j in order:
                half[j] = min(2*row[j], left)
                left -= half[j]
            assert sum(half) == total and all(0 <= x <= 2*y for x, y in zip(half,row))
            halves.append(half)
        for a, half in enumerate(halves):
            degrees = [sum(x * y for x, y in zip(half, row)) for row in A]
            for b in range(a+1):
                controls[a][b] += count * sum(x * y for x, y in zip(degrees, halves[b]))
    upper = max(F(value, 8*N*norms[a]*norms[b]) for a, row in enumerate(controls)
                for b, value in enumerate(row))
    assert upper < F(1, 50)
    return {"missing": cut, "rays": len(w), "orders": len(data["mixture"]),
            "mixed_controls": sum(map(len, controls)), "upper": str(upper)}


def main():
    packet = (Path(__file__).resolve().parent / "complete-vega-one-third-index-three.json").read_bytes()
    data = json.loads(packet)
    assert data["first_index"] == data["last_index"] == 3 and F(data["threshold"]) == F(1,3)
    assert sorted(tuple(c["missing"]) for c in data["cases"]) == [(), (5,), (5,15), (15,)]
    cases = [audit(c) for c in data["cases"]]
    upper = max(F(c["upper"]) for c in cases)
    assert upper == F(5753233, 288000000)
    print(json.dumps({"registered_packet_sha256": sha256(packet).hexdigest(), "cases": cases,
                      "mixed_controls": sum(c["mixed_controls"] for c in cases),
                      "strict_upper": str(upper)}, indent=2))


if __name__ == "__main__":
    main()
