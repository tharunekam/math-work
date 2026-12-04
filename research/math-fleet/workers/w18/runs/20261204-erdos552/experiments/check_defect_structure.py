"""Exact binary-field checks for defect-geometry countermodels; no Lean claim."""

from collections import Counter
import json
from pathlib import Path


MODULI = {4: 0b111, 8: 0b1011, 16: 0b10011, 32: 0b100101}


class Field:
    def __init__(self, q):
        self.q = q
        self.modulus = MODULI[q]
        self.table = [[self._mul(a, b) for b in range(q)] for a in range(q)]

    def _mul(self, a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            b >>= 1
            a <<= 1
            if a & self.q:
                a ^= self.modulus
        return result

    def mul(self, a, b):
        return self.table[a][b]

    def inv(self, a):
        return next(b for b in range(1, self.q) if self.mul(a, b) == 1)

    def form(self, u, v):
        return self.mul(u[0], v[1]) ^ self.mul(u[1], v[0])


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def symplectic(F):
    points = [(x, y) for x in range(F.q) for y in range(F.q) if x or y]
    adjacency = [0] * len(points)
    for i, u in enumerate(points):
        for j in range(i):
            if F.form(u, points[j]) == 1:
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i
    assert all(row.bit_count() == F.q for row in adjacency)
    return points, adjacency


def defect(adjacency):
    E = [0] * len(adjacency)
    for i, row in enumerate(adjacency):
        for j in range(i):
            codegree = (row & adjacency[j]).bit_count()
            assert codegree <= 1
            if not codegree:
                E[i] |= 1 << j
                E[j] |= 1 << i
    return E


def delete(adjacency, edges):
    result = adjacency.copy()
    losses = [0] * len(adjacency)
    for u, v in edges:
        assert (result[u] >> v) & 1
        result[u] ^= 1 << v
        result[v] ^= 1 << u
        losses[u] += 1
        losses[v] += 1
    return result, losses


def explicit_pair(F, points, adjacency):
    index = {p: i for i, p in enumerate(points)}
    c = 2
    c_inv = F.inv(c)
    v, w, a = (index[p] for p in [(1, 0), (0, c), (0, 1)])
    common = index[(c_inv, 1)]
    edges = [(v, a)]
    Z = []
    for t in range(1, F.q):
        z = index[(1, t)]
        b = index[(c_inv, 1 ^ F.mul(t, c_inv))]
        assert F.form(points[z], points[b]) == 1
        assert (adjacency[v] & adjacency[z]) == 1 << a
        assert (adjacency[w] & adjacency[z]) == 1 << b
        edges.append((z, b))
        Z.append(z)
    assert len({u for edge in edges for u in edge}) == 2 * F.q
    modified, losses = delete(adjacency, edges)
    assert max(losses) == 1
    assert losses[w] == losses[common] == 0
    assert (modified[v] & modified[w]) == 1 << common
    E = defect(modified)
    z_mask = sum(1 << z for z in Z)
    assert (E[v] & E[w]) == z_mask
    assert (E[v] >> w) & 1 == 0
    z_c = index[(1, c)]
    adjacent_codegree = (E[v] & E[z_c]).bit_count()
    if F.mul(c, c) ^ c ^ 1:
        assert adjacent_codegree == 0
    assert min(row.bit_count() for row in modified) == F.q - 1
    return {
        "q": F.q, "N": len(points), "c": c,
        "deleted_edges": len(edges), "maximum_degree_loss": max(losses),
        "min_degree": F.q - 1,
        "target_pair": [points[v], points[w]],
        "pair_is_defect_nonedge": True,
        "defect_common_neighbors": (E[v] & E[w]).bit_count(),
        "defect_degrees_at_pair": [E[v].bit_count(), E[w].bit_count()],
        "high_degree_defect_edge": [points[v], points[z_c]],
        "edge_endpoint_defect_degrees": [E[v].bit_count(), E[z_c].bit_count()],
        "edge_defect_codegree": adjacent_codegree,
    }


def matching_claws(F, points, adjacency):
    available = (1 << len(points)) - 1
    matching = []
    for u in range(len(points)):
        if not ((available >> u) & 1):
            continue
        choices = adjacency[u] & available
        if choices:
            v = (choices & -choices).bit_length() - 1
            matching.append((u, v))
            available ^= (1 << u) | (1 << v)
    modified, losses = delete(adjacency, matching)
    E = defect(modified)
    assert len(matching) * (4 * F.q - 2) >= len(points) * F.q
    for u, v in matching:
        for center, partner in [(u, v), (v, u)]:
            leaves = adjacency[partner] & ~(1 << center)
            assert leaves.bit_count() == F.q - 1
            assert leaves & ~E[center] == 0
            assert all(E[z] & leaves == 0 for z in members(leaves))
    return {
        "q": F.q, "N": len(points), "matching_size": len(matching),
        "min_degree": min(row.bit_count() for row in modified),
        "maximum_degree_loss": max(losses),
        "induced_claw_centers": 2 * len(matching),
        "independent_leaves_per_center": F.q - 1,
    }


def conference(F):
    Q = F.q
    q = Q - 1
    points = [(i, x) for i in range(1, Q) for x in range(1, Q)]
    index = {p: i for i, p in enumerate(points)}
    A = [0] * len(points)
    for u, (i, x) in enumerate(points):
        for j in range(1, Q):
            if i != j:
                y = F.mul(i ^ j, F.inv(x))
                A[u] |= 1 << index[(j, y)]
    assert all(row.bit_count() == q - 1 for row in A)
    E = defect(A)
    adjacent_counts = Counter()
    nonadjacent_counts = Counter()
    for u, (i, x) in enumerate(points):
        assert E[u].bit_count() == 3 * (q - 1)
        for v in range(u):
            j, y = points[v]
            expected = i == j or x == y or F.mul(x, j) == F.mul(y, i)
            assert ((E[u] >> v) & 1) == expected
            count = (E[u] & E[v]).bit_count()
            (adjacent_counts if expected else nonadjacent_counts)[count] += 1
    assert set(adjacent_counts) == {q}
    assert set(nonadjacent_counts) == {6}
    return {
        "Q": Q, "cover_parameter": q, "N": q * q,
        "graph_degree": q - 1, "defect_degree": 3 * (q - 1),
        "defect_description": "same fiber i, same coordinate x, or same ratio x/i",
        "adjacent_defect_codegree_counts": dict(adjacent_counts),
        "nonadjacent_defect_codegree_counts": dict(nonadjacent_counts),
    }


if __name__ == "__main__":
    explicit = []
    claws = []
    covers = []
    for q in [4, 8, 16, 32]:
        F = Field(q)
        points, adjacency = symplectic(F)
        explicit.append(explicit_pair(F, points, adjacency))
        claws.append(matching_claws(F, points, adjacency))
        if q <= 16:
            covers.append(conference(F))
    output = {
        "status": "exact finite checks; infinite constructions have paper proofs, not Lean verification",
        "nonadjacent_codegree_countermodels": explicit,
        "many_induced_claws": claws,
        "conference_defect_geometry": covers,
    }
    target = Path(__file__).with_name("defect-structure-checks.json")
    target.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"all_assertions_passed": True, "explicit_cases": len(explicit),
                      "matching_cases": len(claws), "conference_cases": len(covers),
                      "output": str(target)}))
