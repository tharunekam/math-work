"""Finite dot-product bounds for primitive relation rows in dimension five."""
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
import json


def row_norm_bound(directions, max_terms, primitive):
    maximum = -1
    attaining = []
    tested = 0
    admitted = 0
    for u in combinations_with_replacement(range(max_terms + 1), 5):
        if primitive and gcd(*u) != 1:
            continue
        tested += 1
        squared_norm = sum(x * x for x in u)
        scores = sorted(
            (abs(sum(x * y for x, y in zip(u, v))) for v in directions),
            reverse=True,
        )[:max_terms]
        if squared_norm > sum(scores):
            continue
        admitted += 1
        if squared_norm > maximum:
            maximum = squared_norm
            attaining = []
        if squared_norm == maximum:
            attaining.append(dict(sorted_absolute_row=u, largest_scores=scores))
    return dict(
        directions=len(directions),
        positions_tested=tested,
        positions_passing_necessary_inequality=admitted,
        max_squared_norm=maximum,
        attaining_patterns=attaining,
    )


def main():
    ternary = [
        v for v in product((-1, 0, 1), repeat=5)
        if next((x for x in v if x), 0) == 1
    ]
    odds = [v for v in ternary if sum(x != 0 for x in v) % 2]
    general = row_norm_bound(ternary, 6, True)
    odd = row_norm_bound(odds, 6, True)
    gap = row_norm_bound(ternary, 2, False)
    general_bound = isqrt(5 * general["max_squared_norm"] ** 4)
    odd_bound = isqrt(5 * odd["max_squared_norm"] ** 4)
    assert (len(ternary), len(odds)) == (121, 61)
    assert (general["max_squared_norm"], odd["max_squared_norm"], gap["max_squared_norm"]) == (120, 98, 17)
    assert (general_bound, odd_bound) == (32199, 21475)
    print(json.dumps(dict(
        unrestricted_equalities=general,
        odd_equalities=odd,
        unrestricted_gap_inequalities=gap,
        unrestricted_height_bound=general_bound,
        rank_one_primitive_odd_height_bound=odd_bound,
    ), indent=2))


if __name__ == "__main__":
    main()
