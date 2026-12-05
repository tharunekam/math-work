"""Independently test all six-point packet colorings against the stated equivalence."""
from itertools import combinations
from pathlib import Path
import json


def counts():
    vertices = range(6)
    triples = list(combinations(vertices, 3))
    bit = {triple: 1 << i for i, triple in enumerate(triples)}
    packets = [tuple(bit[t] for t in combinations(q, 3))
               for q in combinations(vertices, 4)]

    def chain_mask(points):
        return sum(bit[tuple(points[i:i + 3])] for i in range(len(points) - 2))

    pairs = []
    for k, l in ((4, 4), (5, 3)):
        for lower in combinations(vertices, k):
            for upper in combinations(vertices, l):
                if lower[0] == upper[0] and lower[-1] == upper[-1]:
                    pairs.append((chain_mask(lower), chain_mask(upper)))

    fives = [sum(bit[t] for t in combinations(five, 3))
             for five in combinations(vertices, 5)]
    total = 1 << len(triples)
    result = dict(total_colorings=total, packet=0, convex_order=0, has_true_five=0,
                  original_disjunction=0, convex_six_without_true_five=0,
                  equivalence_failures=0)
    for assignment in range(total):
        convex = True
        for packet in packets:
            a, b, c, d = (bool(assignment & p) for p in packet)
            if not (a == b == c or (a == b and c == d) or b == c == d):
                break
            convex = convex and a == b and c == d
        else:
            true_five = any(assignment & m == m for m in fives)
            joined = any(assignment & lower == 0 and assignment & upper == upper
                         for lower, upper in pairs)
            original = true_five or assignment == 0 or joined
            result["packet"] += 1
            result["convex_order"] += convex
            result["has_true_five"] += true_five
            result["original_disjunction"] += original
            result["convex_six_without_true_five"] += convex and not true_five
            result["equivalence_failures"] += original != (true_five or convex)
    return result


if __name__ == "__main__":
    actual = counts()
    expected = json.loads(Path(__file__).with_name("four-outcome-enumeration.json").read_bytes())
    print(json.dumps(actual, sort_keys=True))
    if actual != expected:
        raise SystemExit("The exhaustive replay disagrees with the saved counts.")
