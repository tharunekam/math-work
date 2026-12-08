"""Independent arithmetic replay of the arbitrary supplier-path interval."""

import itertools
import json
from functools import cache
from math import gcd, isqrt, prod


def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % divisor for divisor in range(3, isqrt(n) + 1, 2))


def interval(endpoint, start, scale):
    return endpoint // (start * scale) + 1, (endpoint - 1) // ((start - 1) * scale)


def path_data(steps):
    multipliers = [(1 << width) * side for width, side in steps]
    # Expanding successive affine maps gives one product for each proper suffix,
    # including the empty suffix at the last subtraction.
    deficit = sum(prod(multipliers[i:]) for i in range(1, len(steps) + 1))
    return multipliers, prod(multipliers), deficit


def exhaustive_arithmetic():
    choices = tuple(itertools.product((1, 2, 3), (1, 2, 3, 5, 7)))
    counts = dict(paths=0, input_path_pairs=0, positive_starts_with_interval=0,
                  singleton_side_intervals=0, bounded_integer_candidates=0,
                  deficit_one_paths=0, deficit_multiplier_minus_one_paths=0)
    for length in range(1, 5):
        for steps in itertools.product(choices, repeat=length):
            counts["paths"] += 1
            multipliers, total, deficit = path_data(steps)
            binary = 1 << sum(w for w, _ in steps)
            sides = prod(s for _, s in steps)
            assert total == binary * sides and 0 < deficit < total
            counts["deficit_one_paths"] += deficit == 1
            counts["deficit_multiplier_minus_one_paths"] += deficit == total - 1
            for start in (1, 2, 3, 5, 11, 17, 127):
                counts["input_path_pairs"] += 1
                values = [start]
                for factor in multipliers:
                    values.append(factor * values[-1] - 1)
                end = values[-1]
                assert end + deficit == total * start
                assert end // total + 1 == start
                assert total * (start - 1) < end < total * start
                if start == 1:
                    continue
                counts["positive_starts_with_interval"] += 1
                lower, upper = interval(end, start, binary)
                assert lower <= sides <= upper
                counts["singleton_side_intervals"] += lower == upper
                # Both endpoints and their neighbors test the floor divisions.
                candidates = {lower - 1, lower, sides, upper, upper + 1}
                if upper - lower <= 8:
                    candidates.update(range(lower, upper + 1))
                for candidate in candidates:
                    counts["bounded_integer_candidates"] += 1
                    feasible = binary * candidate * (start - 1) < end < binary * candidate * start
                    assert feasible == (lower <= candidate <= upper)
    # Deficit=1 and deficit=M-1 are both attainable, so neither strict
    # endpoint bound can be strengthened uniformly by a second integer.
    assert path_data([(3, 7)])[2] == 1
    assert path_data([(1, 1)] * 4)[1:] == (16, 15)
    # The interval only bounds side products. It does not characterize
    # realizability: width one permits just one edge, so E=91 from p=2
    # permits only S=23, despite admitting every S from 23 through 45.
    assert interval(91, 2, 2) == (23, 45) and 2 * 24 * 2 - 1 != 91
    return counts


def level18_certificate():
    seed = 146198757377
    assert pow(53, (2**18) * 23, seed) == seed - 1
    vertices = [183593, 7343719, 308436197, seed]
    assert all(is_prime(n) for n in vertices + [3, 5, 7, 79])
    # Prime factorizations include every ordinary side child at every edge.
    assert 7343719 + 1 == 2**3 * 5 * 183593
    assert 308436197 + 1 == 2 * 3 * 7 * 7343719
    assert seed + 1 == 2 * 3 * 79 * 308436197
    steps = [(3, 5), (1, 3 * 7), (1, 3 * 79)]
    records = []
    for i in (0, 1):
        start = vertices[i]
        multipliers, total, deficit = path_data(steps[i:])
        width = sum(w for w, _ in steps[i:])
        sides = prod(s for _, s in steps[i:])
        assert start * total - deficit == seed
        assert all(b == a * m - 1 for a, m, b in zip(vertices[i:], multipliers, vertices[i + 1:]))
        limits = interval(seed, start, 1 << width)
        assert limits == (sides, sides)
        records.append(dict(start=start, endpoint=seed, multipliers=multipliers,
                            width=width, total_multiplier=total, deficit=deficit,
                            side_interval=limits))
    assert [r["side_interval"] for r in records] == [(24885, 24885), (4977, 4977)]
    # These two different prime suppliers alone force a repeated factor 3
    # under the uniqueness assumption of the existing W154 obstruction.
    assert seed != 308436197 and (seed + 1) % 3 == (308436197 + 1) % 3 == 0
    return dict(base=53, level=18, odd_divisor=23, seed=seed, vertices=vertices,
                direct_shared_supplier_factor=3, profiles=records,
                all_lengths=all_multiplier_words(vertices[0], seed),
                archived_seed_source="research/math-fleet/workers/w154/valuation53/odd-parts/certificate.json",
                archived_seed_blob="eb8ab28593ed4a46032c4d614ba997e093a6be08")


@cache
def even_divisors(value):
    result = set()
    for divisor in range(1, isqrt(value) + 1):
        if value % divisor:
            continue
        for candidate in (divisor, value // divisor):
            if candidate % 2 == 0:
                result.add(candidate)
    return sorted(result)


def all_multiplier_words(start, end):
    """Exhaust every length; a path's positive multipliers are even and at least two."""
    low, high = interval(end, start, 1)
    forward, backward = set(), set()
    full_words = 0

    def append_all(remaining, value, prefix):
        nonlocal full_words
        if remaining == 1:
            full_words += 1
            if value == end:
                forward.add(prefix)
            return
        # This includes the one-edge suffix whose multiplier is remaining.
        for m in even_divisors(remaining):
            append_all(remaining // m, m * value - 1, prefix + (m,))

    def undo(remaining, deficit, suffix):
        if remaining == 1:
            if deficit == 0:
                backward.add(suffix)
            return
        if not 0 < deficit < remaining:
            return
        # For a last multiplier m, D_final = m * D_prefix + 1.
        # gcd(M,0)=M handles the last one-edge reconstruction as well.
        for m in even_divisors(gcd(remaining, deficit - 1)):
            undo(remaining // m, (deficit - 1) // m, (m,) + suffix)

    for total in range(low, high + 1):
        append_all(total, start, ())
        undo(total, total * start - end, ())
    assert forward == backward
    expected = {(42, 20, 2, 474), (70, 2, 2, 6, 474), (60, 2, 14, 474), (40, 42, 474)}
    assert forward == expected
    assert {prod(word) for word in forward} == {796320}
    prime_paths = []
    for word in sorted(forward):
        values = [start]
        for m in word:
            values.append(m * values[-1] - 1)
        if all(is_prime(v) for v in values):
            prime_paths.append(values)
    assert prime_paths == [[183593, 7343719, 308436197, 146198757377]]
    composite_filters = {42: 5, 70: 11, 60: 71}
    assert all((m * start - 1) % d == 0 and 1 < d < m * start - 1
               for m, d in composite_filters.items())
    return dict(multiplier_range=[low, high], ordered_factorizations_checked=full_words,
                all_matching_words=sorted(forward), only_prime_path=prime_paths[0],
                excluded_first_multipliers=composite_filters)


if __name__ == "__main__":
    print(json.dumps({"exhaustive": exhaustive_arithmetic(), "level18": level18_certificate()},
                     indent=2))
