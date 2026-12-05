"""Check the mixed rank 2 and 4 support family in the affine space AG(3,4)."""

from collections import Counter
from itertools import combinations
from typing import Iterable


ORDER = 64
POINTS = range(ORDER)
Support = frozenset[int]


def field_product(left: int, right: int) -> int:
    """Multiply polynomial coordinates modulo X² + X + 1 over F₂."""
    product = 0
    while right:
        if right & 1:
            product ^= left
        right >>= 1
        left <<= 1
        if left & 4:
            left ^= 7
    return product


def scale(scalar: int, point: int) -> int:
    """Pack three base-four coordinates, least significant first."""
    result = 0
    for shift in (0, 2, 4):
        result |= field_product(scalar, (point >> shift) & 3) << shift
    return result


def union_mask(masks: Iterable[int]) -> int:
    result = 0
    for mask in masks:
        result |= mask
    return result


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run Python without -O so every assertion is checked.")

    directions = sorted(
        {frozenset(scale(a, v) for a in range(4)) for v in range(1, ORDER)},
        key=sorted,
    )
    assert len(directions) == 21
    assert all(len(d) == 4 and 0 in d for d in directions)
    assert Counter(x for d in directions for x in d if x) == Counter(range(1, ORDER))

    colors: dict[Support, int] = {}
    all_lines: set[Support] = set()
    for index, direction in enumerate(directions):
        lines = {frozenset(x ^ v for v in direction) for x in POINTS}
        assert len(lines) == 16
        assert Counter(x for line in lines for x in line) == Counter(POINTS)
        assert all_lines.isdisjoint(lines)
        all_lines.update(lines)
        for line in lines:
            if index < 5:
                assert line not in colors
                colors[line] = min(direction - {0})
            else:
                for x, y in combinations(line, 2):
                    pair = frozenset((x, y))
                    assert pair not in colors
                    colors[pair] = x ^ y
    assert len(all_lines) == 336

    supports = list(colors)
    sizes = Counter(map(len, supports))
    assert sizes == {2: 1536, 4: 80}
    assert len(supports) == 1616
    pair_multiplicity = Counter(
        pair for support in supports for pair in combinations(sorted(support), 2)
    )
    assert pair_multiplicity == Counter(combinations(POINTS, 2))
    assert len(pair_multiplicity) == 2016

    incidences = [0] * ORDER
    seen_colors = [set() for _ in POINTS]
    ranks_at_point = [Counter() for _ in POINTS]
    for index, support in enumerate(supports):
        color = colors[support]
        assert 0 < color < ORDER
        assert all((x ^ color) in support for x in support)
        for x in support:
            assert color not in seen_colors[x]
            seen_colors[x].add(color)
            ranks_at_point[x][len(support)] += 1
            incidences[x] |= 1 << index
    assert all(counts == {2: 48, 4: 5} for counts in ranks_at_point)
    assert all(mask.bit_count() == 53 for mask in incidences)
    assert len(set(colors.values())) == 53

    closed = [union_mask(incidences[x] for x in s) for s in supports]
    assert all(closed[i].bit_count() - 1 == 52 * len(s) for i, s in enumerate(supports))
    assert Counter(mask.bit_count() - 1 for mask in closed) == {104: 1536, 208: 80}
    full = (1 << len(supports)) - 1
    for adjacent in closed:
        assert adjacent != full
        within_two = 0
        remaining = adjacent
        while remaining:
            lowest_bit = remaining & -remaining
            within_two |= closed[lowest_bit.bit_length() - 1]
            remaining ^= lowest_bit
        assert within_two == full

    # Evaluate the two alternatives in admissibleRank at the attained rank 2.
    n, m, t = ORDER, len(supports), 2
    first_left = m + 2 * ((n - 1) // (t - 1) + (t - 1) ** 2) + t**2
    numerator = ((t - 2) * n + t**2) * (
        n + 1 - ((n - 1) // (t - 1) + (t - 1) * (2 * t - 3))
    )
    factor = t * (t - 1)
    denominator = factor**2 * (n - t) * (n - t - 1) + factor * numerator
    assert (first_left, 3 * n, numerator, denominator) == (1748, 192, 4, 15136)
    assert first_left > 3 * n and (m - 1 - n) * denominator >= numerator**2
    assert 80 > ORDER and 1536 > ORDER
    print("PASS: 64 points, 80 four-point supports, 1536 pairs, 2016 unique point pairs")
    print("Point degree 53; conflict degrees 104 and 208; diameter 2; 53 proper XOR colors")


if __name__ == "__main__":
    main()
