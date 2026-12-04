"""Exact rational check of a four-point counterexample to automatic coverage.

This checks finite arithmetic; it is not a Lean proof of Erdős104.
"""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import platform


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def neg(a):
    return (-a[0], -a[1])


def norm_sq(a):
    return a[0] ** 2 + a[1] ** 2


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def point_json(a):
    return [str(a[0]), str(a[1])]


points = {
    'p1': (F(0), F(1)),
    'p2': (F(16, 5), F(1)),
    'p3': (F(8, 5), F(9, 5)),
    'p4': (F(8, 5), F(1, 5)),
}
P = set(points.values())
triple_checks = []
unit_centers = set()
for labels in combinations(points, 3):
    a, b, c = [points[label] for label in labels]
    ba, ca = sub(b, a), sub(c, a)
    determinant = det(ba, ca)
    assert determinant != 0
    u = (2 * ba[0], 2 * ba[1])
    v = (2 * ca[0], 2 * ca[1])
    r = norm_sq(b) - norm_sq(a)
    s = norm_sq(c) - norm_sq(a)
    denominator = det(u, v)
    center = ((r * v[1] - u[1] * s) / denominator,
              (u[0] * s - r * v[0]) / denominator)
    radius_sq = norm_sq(sub(a, center))
    assert all(norm_sq(sub(points[label], center)) == radius_sq for label in labels)
    triple_checks.append({'points': labels, 'determinant': str(determinant),
                          'circumcenter': point_json(center),
                          'circumradius_squared': str(radius_sq)})
    if radius_sq == 1:
        unit_centers.add(center)

assert unit_centers == {(F(1), F(1)), (F(11, 5), F(1))}
C = sorted(unit_centers)
incidences = {(p, c) for p, c in product(P, C) if norm_sq(sub(p, c)) == 1}
D = {sub(p, c) for p, c in incidences}
assert len(D) == 6 and all(norm_sq(d) == 1 for d in D)
assert {neg(d) for d in D} == D
eligible_pairs = {(a, b) for a, b in product(D, D) if a != b and add(a, b) != (0, 0)}
pair_sums = {add(a, b) for a, b in eligible_pairs}
assert len(eligible_pairs) == 24 and len(pair_sums) == 12
assert all(sum(1 for a, b in eligible_pairs if add(a, b) == s) == 2 for s in pair_sums)

# Any translation with positive coverage must be p-s for some p in P, s in S.
candidates = {sub(p, s) for p, s in product(P, pair_sums)}
covered = {x: sum(add(x, s) in P for s in pair_sums) for x in candidates}
maximum = max(covered.values())
best = sorted(x for x, count in covered.items() if count == maximum)
assert maximum < len(pair_sums)

center_degrees = {c: sum((p, c) in incidences for p in P) for c in C}
point_degrees = {p: sum((p, c) in incidences for c in C) for p in P}
assert all(degree == 3 for degree in center_degrees.values())
assert min(point_degrees.values()) == 1
contact_chords = []
for c in C:
    contact_points = [p for p in P if (p, c) in incidences]
    for p, q in combinations(contact_points, 2):
        chord_sq = norm_sq(sub(p, q))
        assert F(1, 4) <= chord_sq < 4
        contact_chords.append(str(chord_sq))
pair_multiplicities = []
for a, b in combinations(points, 2):
    count = sum((points[a], c) in incidences and (points[b], c) in incidences for c in C)
    assert count <= 2
    pair_multiplicities.append({'points': [a, b], 'common_unit_centers': count})

epsilon = F(1, 10)
assert len(C) > epsilon * len(P) ** 2
assert all(degree >= epsilon * len(P) for degree in point_degrees.values())
assert all(0 <= coordinate < 6 for p in P for coordinate in p)

positive_cores = []
for center_size in range(1, len(C) + 1):
    for core_centers_tuple in combinations(C, center_size):
        core_centers = set(core_centers_tuple)
        for point_size in range(1, len(P) + 1):
            for core_labels in combinations(points, point_size):
                core_points = {points[label] for label in core_labels}
                core_inc = {(p, c) for p, c in product(core_points, core_centers)
                            if norm_sq(sub(p, c)) == 1}
                if not all(sum((p, c) in core_inc for p in core_points) >= 3
                           for c in core_centers):
                    continue
                if not all(sum((p, c) in core_inc for c in core_centers) >= 1
                           for p in core_points):
                    continue
                core_directions = {sub(p, c) for p, c in core_inc}
                core_sums = {add(a, b) for a, b in product(core_directions, core_directions)
                             if a != b and add(a, b) != (0, 0)}
                core_shifts = {sub(p, s) for p, s in product(core_points, core_sums)}
                core_maximum = max(sum(add(x, s) in core_points for s in core_sums)
                                   for x in core_shifts)
                assert core_maximum < len(core_sums)
                positive_cores.append({
                    'point_labels': core_labels,
                    'centers': [point_json(c) for c in sorted(core_centers)],
                    'direction_count': len(core_directions),
                    'distinct_eligible_pair_sum_count': len(core_sums),
                    'maximum_pair_sums_covered': core_maximum,
                    'full_coverage_impossible': True})
assert len(positive_cores) == 3

receipt = {
    'arithmetic': 'Python fractions.Fraction; no floating-point operations',
    'python_version': platform.python_version(),
    'command': ['python3', str(Path(__file__).resolve())],
    'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'points': {label: point_json(p) for label, p in points.items()},
    'all_triples': triple_checks,
    'all_qualifying_unit_centers': [point_json(c) for c in C],
    'squared_distance_table': [
        {'center': point_json(c), 'values': {label: str(norm_sq(sub(p, c))) for label, p in points.items()}}
        for c in C],
    'incidence_directions': [point_json(d) for d in sorted(D)],
    'unit_direction_count': len(D),
    'direction_set_closed_under_negation': True,
    'eligible_ordered_pair_count': len(eligible_pairs),
    'distinct_nonzero_pair_sums': [point_json(s) for s in sorted(pair_sums)],
    'distinct_nonzero_pair_sum_count': len(pair_sums),
    'full_coverage_impossible_by_cardinality': len(pair_sums) > len(P),
    'exhaustive_positive_coverage_translation_candidate_count': len(candidates),
    'maximum_distinct_pair_sums_covered_by_one_translate': maximum,
    'maximum_ordered_pairs_covered_by_one_translate': 2 * maximum,
    'maximizing_translations': [point_json(x) for x in best],
    'center_degrees': [center_degrees[c] for c in C],
    'point_degrees': {label: point_degrees[p] for label, p in points.items()},
    'contact_chord_squared_values': sorted(set(contact_chords)),
    'point_pair_multiplicities': pair_multiplicities,
    'density_parameter': str(epsilon),
    'strict_circle_density_at_this_finite_size': True,
    'minimum_point_degree_at_this_finite_size': True,
    'all_points_in_half_open_six_box': True,
    'all_nonempty_three_rich_positive_point_degree_subcores': positive_cores,
    'status': 'ALL_EXACT_ARITHMETIC_ASSERTIONS_PASSED',
    'limitation': 'This finite example does not refute an inverse theorem restricted to sufficiently large configurations at a fixed positive quadratic density.'
}
output = Path(__file__).with_name('coverage-gap-arithmetic.json')
output.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({key: receipt[key] for key in [
    'status', 'all_qualifying_unit_centers', 'unit_direction_count',
    'distinct_nonzero_pair_sum_count',
    'maximum_distinct_pair_sums_covered_by_one_translate',
    'maximum_ordered_pairs_covered_by_one_translate',
    'maximizing_translations']}, indent=2))
