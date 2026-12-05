"""Check the grid-potential criterion for every nonempty split over F_2^2."""

from itertools import combinations
import json

from lift import direction, edge, lift


def primitive(base, part, a, b):
    origin = part[0]
    if a == origin or b == origin:
        return 0
    return base[direction(origin, a, b)]


def check_grid(base, graph, left, right):
    potential = {(left[0], right[0]): 0}
    for a in left:
        for b in right:
            if a != left[0]:
                potential[a, b] = (potential[left[0], b] ^ primitive(base, left, a, left[0])
                                   ^ edge(graph, a ^ b, left[0] ^ b))
            elif b != right[0]:
                potential[a, b] = (potential[a, right[0]] ^ primitive(base, right, b, right[0])
                                   ^ edge(graph, a ^ b, a ^ right[0]))
    for a, x in combinations(left, 2):
        for b in right:
            if edge(graph, a ^ b, x ^ b) != primitive(base, left, a, x) ^ potential[a, b] ^ potential[x, b]:
                return False
    for b, y in combinations(right, 2):
        for a in left:
            if edge(graph, a ^ b, a ^ y) != primitive(base, right, b, y) ^ potential[a, b] ^ potential[a, y]:
                return False
    return True


def test():
    n = 4
    pairs = list(combinations(range(n), 2))
    sets = [s for i in range(1, n + 1) for s in combinations(range(n), i)]
    tests = direct_sum_tests = 0
    for lower in (0, 1):
        base = {(1, 2, 3): lower}
        for left in sets:
            for right in sets:
                compatible = 0
                vertices = left + tuple(n + b for b in right)
                faces = list(combinations(vertices, 4))
                for word in range(1 << len(pairs)):
                    graph = {p: (word >> i) & 1 for i, p in enumerate(pairs)}
                    full = lift(base, graph, n)
                    direct = all(sum(full[direction(*t)] for t in combinations(face, 3)) % 2 == 0 for face in faces)
                    assert direct == check_grid(base, graph, left, right)
                    compatible += direct
                    tests += 1
                a, b = len(left), len(right)
                if len({x ^ y for x in left for y in right}) == a*b:
                    cycle_rank = b*a*(a-1)//2 + a*b*(b-1)//2 - a*b + 1
                    assert compatible * 2**cycle_rank == 1 << len(pairs)
                    direct_sum_tests += 1
    return {"ambient_half_size": n, "grid_vs_face_comparisons": tests,
            "exact_direct_sum_probability_comparisons": direct_sum_tests, "mismatches": 0}


if __name__ == "__main__":
    print(json.dumps(test(), indent=2))
