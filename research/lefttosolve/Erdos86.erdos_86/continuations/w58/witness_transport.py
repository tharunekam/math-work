"""Exact Q3 check of the two marginals of one designated matching witness."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json


def ambient_edges(n):
    return [(i, x) for i in range(n) for x in range(1 << n) if not x & (1 << i)]


def coordinate_squares(n):
    for i, j in combinations(range(n), 2):
        for x in range(1 << n):
            if not x & ((1 << i) | (1 << j)):
                yield {(i, x), (i, x ^ (1 << j)), (j, x), (j, x ^ (1 << i))}


def edge(i, x):
    return i, x & ~(1 << i)


def flag(graph, x, i, k):
    """Ordered bits of the oriented i-root, its opposite, and the two k-sides."""
    return tuple(int(e in graph) for e in (
        edge(i, x), edge(i, x ^ (1 << k)), edge(k, x), edge(k, x ^ (1 << i))
    ))


def labelled_q2_graph(bits):
    return {e for bit, e in zip(bits, [(0, 0), (0, 2), (1, 0), (1, 1)]) if bit}


def glued_graph(left, right):
    """Use axis 2 as the witness and only the rungs at sites 0 and 1."""
    return (labelled_q2_graph(left)
            | {(i, x + 4) for i, x in labelled_q2_graph(right)}
            | {(2, 0), (2, 1)})


def rooted_law(graph):
    counts = Counter(flag(graph, x, i, k)
                     for x in range(8) for i in range(3) for k in range(3) if k != i)
    return {kind: Fraction(count, 48) for kind, count in counts.items()}


def check_two_face_stars(present):
    """Test all prescribed partner flags at every hole in every labelled square."""
    base_edges = ambient_edges(2)
    checked = 0
    for mask in range(15):
        base = {e for bit, e in enumerate(base_edges) if mask & (1 << bit)}
        holes = [e for e in base_edges if e not in base]
        squares = list(coordinate_squares(2 + len(holes)))
        for prescriptions in product(present, repeat=len(holes)):
            graph = set(base)
            for fresh, ((i, x), bits) in enumerate(zip(holes, prescriptions), start=2):
                k = 1 - i
                image = x ^ (1 << fresh)
                labelled = [edge(i, image), edge(i, image ^ (1 << k)),
                            edge(k, image), edge(k, image ^ (1 << i))]
                graph.update(e for e, bit in zip(labelled, bits) if bit)
                graph.update([edge(fresh, x), edge(fresh, x ^ (1 << i))])
            for fresh, ((i, x), bits) in enumerate(zip(holes, prescriptions), start=2):
                assert flag(graph, x, i, fresh) == (0, 1, 1, 1)
                assert flag(graph, x ^ (1 << fresh), i, 1 - i) == bits
            assert all(not square <= graph for square in squares)
            checked += 1
    assert checked == 8**4 - 1
    return checked


def main():
    edges = ambient_edges(3)
    squares = list(coordinate_squares(3))
    masks = [sum(1 << edges.index(e) for e in square) for square in squares]
    feasible = [mask for mask in range(1 << len(edges))
                if all((mask & square) != square for square in masks)]
    best = max(feasible, key=int.bit_count)
    graph = {e for bit, e in enumerate(edges) if best & (1 << bit)}
    primal = Fraction(len(graph), len(edges))
    # Each edge belongs to two of the six squares, each with at most three edges.
    assert all(sum(e in square for square in squares) == 2 for e in edges)
    dual = Fraction(3 * len(squares), 2 * len(edges))
    assert primal == dual == Fraction(3, 4)
    assert len(feasible) == 2902

    all_pairs = set()
    for mask in feasible:
        candidate = {e for bit, e in enumerate(edges) if mask & (1 << bit)}
        if flag(candidate, 0, 0, 2) == (0, 1, 1, 1):
            all_pairs.add((flag(candidate, 0, 0, 1), flag(candidate, 4, 0, 1)))
    missing = [(0, o, a, b) for o in (0, 1) for a in (0, 1) for b in (0, 1)]
    present = [(1, o, a, b) for o in (0, 1) for a in (0, 1) for b in (0, 1)
               if (o, a, b) != (1, 1, 1)]
    assert all_pairs == {(a, b) for a in missing for b in present}
    for a, b in sorted(all_pairs):
        witness = glued_graph(a, b)
        assert all(not square <= witness for square in squares)
        assert flag(witness, 0, 0, 2) == (0, 1, 1, 1)
        assert (flag(witness, 0, 0, 1), flag(witness, 4, 0, 1)) == (a, b)

    mu = Counter(rooted_law(graph))
    assert sum(mu[a] for a in missing) == 1 - primal
    assert sum(mu[b] for b in present) == primal
    weights = {(a, b): mu[a] * mu[b] / primal for a, b in all_pairs}
    assert all(z >= 0 for z in weights.values())
    for a in missing:
        assert sum(weights[a, b] for b in present) == mu[a]
    for b in present:
        assert sum(weights[a, b] for a in missing) <= mu[b]
    assert sum(weights.values()) == 1 - primal
    print(json.dumps({
        "square_free_labelled_q3": len(feasible),
        "baseline_primal_edges": [list(e) for e in sorted(graph)],
        "baseline_primal_density": str(primal),
        "baseline_dual_density": str(dual),
        "missing_flags": len(missing),
        "present_flags": len(present),
        "compatible_pairs": len(all_pairs),
        "simultaneous_square_prescriptions": check_two_face_stars(present),
        "feasible_transport_mass": str(sum(weights.values())),
        "transport_primal_density": str(primal),
        "transport_dual_density": str(dual),
    }, indent=2))


if __name__ == "__main__":
    main()
