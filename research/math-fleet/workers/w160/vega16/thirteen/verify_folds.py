"""Verify the Vega16 support census against the registered 13-vertex Vega graph.

Run from any directory. The previous four tables fix the residual universe.
The positive witnesses are verified directly. All negative claims are checked
by a complete finite-domain search, leaving every target color available
unless the particular tier explicitly fixes it.
"""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from model import EDGES, NEIGHBORS, vertices


def load(path):
    return json.loads((ROOT / path).read_text())


def target_adjacent(x, y):
    if x > y:
        return target_adjacent(y, x)
    if y < 5:
        return y - x in (2, 3)
    if x < 5:
        return y - 5 in ((0, 3) if x < 2 else (1, 4) if x < 4 else (2, 5))
    return (x + 3, y + 3) in EDGES


TARGET = [sum(1 << y for y in range(13) if target_adjacent(x, y)) for x in range(13)]
ALL = (1 << 13) - 1
UNIONS = [0] * (ALL + 1)
for mask in range(1, ALL + 1):
    bit = mask & -mask
    UNIONS[mask] = UNIONS[mask ^ bit] | TARGET[bit.bit_length() - 1]


def domain(source, tier):
    if tier == 0:
        if source >= 8:
            return 1 << (source - 3)
        return 3 if source < 3 else 12 if source < 6 else 16
    if tier == 1 and source < 8:
        return 31
    return ALL


def feasible(mask, tier):
    live = list(vertices(mask))
    neighbors = {v: list(vertices(NEIGHBORS[v] & mask)) for v in live}

    def visit(colors):
        pending = live.copy()
        while pending:
            v = pending.pop()
            for u in neighbors[v]:
                reduced = colors[u] & UNIONS[colors[v]]
                if not reduced:
                    return False
                if colors[u] != reduced:
                    colors[u] = reduced
                    pending.append(u)
        choices = [v for v in live if colors[v].bit_count() > 1]
        if not choices:
            return True
        v = min(choices, key=lambda u: (colors[u].bit_count(), -len(neighbors[u]), -u))
        for c in vertices(colors[v]):
            child = colors.copy()
            child[v] = 1 << c
            if visit(child):
                return True
        return False

    return visit({v: domain(v, tier) for v in live})


def verify():
    old = load("support-homomorphisms.json")["maximal_homomorphic_masks"]
    for name in ("nine", "ten", "circular"):
        old += load(f"{name}/support-extension.json")["maximalHomomorphisms"]
    rows = load("thirteen/folds.json")
    positive_crowns = (768, 6144, 16896, 36864)
    residual = [m for m in range(1, 1 << 16)
                if m & 255 and all(m & pair for pair in positive_crowns)
                and not any((m & r["mask"]) == m for r in old)]
    assert len(residual) == 655
    coverage = []
    for tier, witnesses in enumerate(rows["maximal_maps"]):
        for row in witnesses:
            mask, phi = row["mask"], row["phi"]
            assert mask in residual and len(phi) == 16
            assert all(0 <= c < 13 for c in phi)
            assert all(domain(v, tier) & (1 << phi[v]) for v in vertices(mask))
            assert all(target_adjacent(phi[u], phi[v]) for u, v in EDGES
                       if (mask >> u) & 1 and (mask >> v) & 1)
        positive = {m for m in residual if any((m & r["mask"]) == m for r in witnesses)}
        assert all(not feasible(m, tier) for m in residual if m not in positive)
        coverage.append(positive)
    assert coverage[0] <= coverage[1] <= coverage[2]
    assert [len(c) for c in coverage] == [367, 427, 539]
    assert sorted(set(residual) - coverage[-1]) == sorted(rows["no_homomorphism"])
    assert len(rows["no_homomorphism"]) == 116
    prescribed = []
    for bits in range(64):
        phi = [(bits >> i) & 1 for i in range(3)]
        phi += [2 + ((bits >> i) & 1) for i in range(3, 6)] + [4, 4] + list(range(5, 13))
        defects = [[u, v] for u, v in EDGES if not target_adjacent(phi[u], phi[v])]
        assert defects
        if len(defects) == 1:
            prescribed.append({"edge": defects[0], "phi": phi})
    assert prescribed == rows["one_defect_maps"]
    print(json.dumps({"residual": len(residual), "covered_per_tier": list(map(len, coverage)),
                      "no_map": len(residual) - len(coverage[-1]),
                      "one_defect_edges": [row["edge"] for row in prescribed]}, sort_keys=True))


if __name__ == "__main__":
    verify()
