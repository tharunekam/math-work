"""Replay the N3 sparse-half support obstruction with exact integer arithmetic."""
from itertools import combinations
import json

weights = [16, 21, 11, 6, 16, 25, 18, 13, 24, 22, 21, 2, 5]
vertices = range(13)
denominator = sum(weights)
a = {2, 3, 5, 7, 8, 10, 11}
b = {2, 3, 5, 7, 8, 10, 12}
outside = set(vertices) - (a | b)

def adjacent(i, j):
    if i > j:
        return adjacent(j, i)
    if j < 5:
        return (j-i) % 5 in (2, 3)
    if i < 5:
        t = j - 5
        return (t in (0, 3) and i < 2 or t in (1, 4) and 2 <= i < 4
                or t in (2, 5) and i == 4)
    t, u = i - 5, j - 5
    return (u < 6 and (u-t) % 6 in (1, 5) or u == 6 and t in (0, 2, 4)
            or u == 7 and t in (1, 3, 5, 6))

edges = [(i, j) for i, j in combinations(vertices, 2) if adjacent(i, j)]
def cost(x):
    return 2 * sum(x[i] * x[j] for i, j in edges)

def mass(S):
    return sum(weights[i] for i in S)

def all_subsets():
    for size in range(14):
        yield from combinations(vertices, size)

assert denominator == 200 and min(weights) > 0 and len(edges) == 28
pairs = [(0, 1), (0, 4), (1, 2), (2, 3), (3, 4)]
assert all(50 * mass(pair) < 11 * denominator for pair in pairs)
assert weights[6] <= weights[5] and weights[9] <= weights[8] <= weights[5]
assert 2 * mass(range(5)) <= denominator and min(mass(a), mass(b)) > denominator // 2
assert 25 * cost(weights) > 4 * denominator**2
largest_independent_mass = max(mass(S) for S in all_subsets()
                               if not any(i in S and j in S for i, j in edges))
assert 5 * largest_independent_mass < 2 * denominator

# On each fixed support, transfer mass between any two unsaturated coordinates.
# The resulting quadratic has nonpositive second derivative. An endpoint has
# no larger cost and one fewer unsaturated coordinate. Repetition yields a
# minimizer with at most one coordinate strictly between zero and its capacity.
best = [None] * 6
for saturated in all_subsets():
    left = denominator // 2 - mass(saturated)
    if left < 0:
        continue
    candidates = [None] if left == 0 else [i for i in vertices
                                            if i not in saturated and left < weights[i]]
    for partial in candidates:
        x = [weights[i] if i in saturated else 0 for i in vertices]
        if partial is not None:
            x[partial] = left
        k = sum(x[i] > 0 for i in outside)
        q = cost(x)
        for limit in range(k, 6):
            if best[limit] is None or q < best[limit][0]:
                best[limit] = (q, x)
assert [v[0] for v in best] == [1674, 1632, 1628, 1132, 908, 908]
assert best[2][0] * 25 > denominator**2 >= best[3][0] * 25
print(json.dumps(dict(weights=weights, denominator=denominator, signed_A_mass=mass(a),
                      signed_B_mass=mass(b), independent_max=largest_independent_mass,
                      total_ordered_cost=cost(weights), outside_union=sorted(outside),
                      sparse_threshold=denominator**2 // 25,
                      exact_minima_with_at_most_k_outside=[v[0] for v in best],
                      minimizing_sparse_halves=[v[1] for v in best]), indent=2))
