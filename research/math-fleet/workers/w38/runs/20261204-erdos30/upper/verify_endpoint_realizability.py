"""Exhaustive exact comparison of incidence energy and coordinate realizability."""
from itertools import combinations, permutations, product
import json


def inspect(size, largest):
    edges = list(combinations(range(size), 2))
    trials = 0
    realized = 0
    least_positive_defect = None
    for labels in permutations(range(1, largest + 1), len(edges)):
        squared_norm = sum(x * x for x in labels)
        for signs in product((-1, 1), repeat=len(edges)):
            trials += 1
            divergence = [0] * size
            # Independently recover coordinates from the star at the first vertex.
            star = [0] * size
            for (i, j), label, sign in zip(edges, labels, signs):
                distance = sign * label
                divergence[i] -= distance
                divergence[j] += distance
                if i == 0:
                    star[j] = distance
            direct = all(star[j] - star[i] == sign * label
                         for (i, j), label, sign in zip(edges, labels, signs))
            defect = size * squared_norm - sum(x * x for x in divergence)
            assert defect >= 0 and (defect == 0) == direct
            # P d = BᵀBd/k, so k times the scalar defect is its squared integer residual.
            residual = sum((size * label - sign * (divergence[j] - divergence[i])) ** 2
                           for (i, j), label, sign in zip(edges, labels, signs))
            assert residual == size * defect
            if direct:
                realized += 1
                marks = sorted(x - min(star) + 1 for x in star)
                assert len(set(marks)) == size and marks[-1] <= largest + 1
                assert {b - a for a, b in combinations(marks, 2)} == set(labels)
            elif least_positive_defect is None or defect < least_positive_defect:
                least_positive_defect = defect
    return dict(vertices=size, largest_label=largest, assignments=trials,
                realized=realized, smallest_observed_positive_defect=least_positive_defect)


print(json.dumps([inspect(3, 6), inspect(4, 6)], indent=2))
