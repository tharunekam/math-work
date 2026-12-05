"""Certify non-extension of a specified nine-vertex 3-graph boundary by finite enumeration.

Four vertices are light. On every triple containing at least two heavy vertices,
fix the displayed graph. Partition the remaining triples by their light vertices.
Only 108 assignments to triples with exactly two light vertices survive the
corresponding quartet constraints. Exhaust their completions on the four light
triples. The proof uses only Python's standard library and no search solver.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import hashlib
import json


LIGHT = tuple(range(4))
HEAVY = tuple(range(4, 9))
VERTICES = LIGHT + HEAVY
TRIPLES = tuple(combinations(VERTICES, 3))
QUARTETS = tuple(combinations(VERTICES, 4))
EDGES = frozenset(tuple(map(int, name)) for name in (
    '012 014 015 017 018 024 025 027 028 034 035 036 047 048 057 058 '
    '067 068 126 134 136 137 138 146 156 167 178 234 236 237 238 246 '
    '256 267 268 278 345 348 356 357 358 468 478 568 578'
).split())
ALLOWED = (0, 2, 3)
PAIRS = tuple(combinations(LIGHT, 2))
INNER = tuple(combinations(LIGHT, 3))
BOUNDARY = frozenset(t for t in TRIPLES if sum(i in HEAVY for i in t) >= 2)


def edge_count(graph, quartet):
    return sum(t in graph for t in combinations(quartet, 3))


def name(vertices):
    return ''.join(map(str, vertices))


def pair_extensions(boundary, pair):
    """Record which heavy vertices complete this light pair to an edge."""
    a, b = pair
    choices = []
    for bits in product((False, True), repeat=len(HEAVY)):
        selected = frozenset(h for h, bit in zip(HEAVY, bits) if bit)
        if all(((a, i, j) in boundary) + ((b, i, j) in boundary) +
               (i in selected) + (j in selected) in ALLOWED for i, j in combinations(HEAVY, 2)):
            choices.append(selected)
    return choices


def main():
    assert len(TRIPLES) == 84 and len(QUARTETS) == 126 and len(EDGES) == 45
    assert EDGES <= set(TRIPLES)
    defects = {q: edge_count(EDGES, q) for q in QUARTETS if edge_count(EDGES, q) not in ALLOWED}
    assert defects == {LIGHT: 1}
    boundary = EDGES & BOUNDARY
    choices = [pair_extensions(boundary, p) for p in PAIRS]
    assert [len(c) for c in choices] == [3, 3, 2, 1, 2, 3]
    complete_patterns = Counter()
    rejected_pair_assignments = 0
    extension_count = 0
    for choices_by_pair in product(*choices):
        middle = {(*p, h) for p, selected in zip(PAIRS, choices_by_pair) for h in selected}
        inner_choices = []
        for t in INNER:
            counts = [sum((*p, h) in middle for p in combinations(t, 2)) for h in HEAVY]
            inner_choices.append([bit for bit in (0, 1) if all(c + bit in ALLOWED for c in counts)])
        if not all(inner_choices):
            rejected_pair_assignments += 1
            continue
        for bits in product(*inner_choices):
            graph = boundary | middle | {t for t, bit in zip(INNER, bits) if bit}
            assert graph & BOUNDARY == boundary
            assert all(edge_count(graph, q) in ALLOWED for q in QUARTETS if q != LIGHT)
            complete_patterns[''.join(map(str, bits))] += 1
            extension_count += 1
            assert edge_count(graph, LIGHT) not in ALLOWED
    assert extension_count == sum(complete_patterns.values()) and extension_count > 0
    # This is an independent exhaustive enumeration on 4 inner triples for each
    # of the 108 pair assignments. It cross-checks the factorization into triples.
    direct = Counter()
    check_quads = [q for q in QUARTETS if sum(i in LIGHT for i in q) == 3]
    for chosen in product(*choices):
        middle = {(*p, h) for p, selected in zip(PAIRS, chosen) for h in selected}
        for bits in product((0, 1), repeat=len(INNER)):
            graph = boundary | middle | {t for t, bit in zip(INNER, bits) if bit}
            if all(edge_count(graph, q) in ALLOWED for q in check_quads):
                direct[''.join(map(str, bits))] += 1
    assert direct == complete_patterns
    # Every repair must change an inner triple and some exactly-one-heavy
    # triple: changing each inner bit invalidates its own three-light quartet.
    # The sole inner triple on that quartet is the bit that changed.
    forcing = {'012': 6, '013': 4, '023': 4, '123': 5}
    for t in INNER:
        q = (*t, forcing[name(t)])
        assert edge_count(EDGES ^ {t}, q) not in ALLOWED
        assert tuple(combinations(tuple(v for v in q if v in LIGHT), 3)) == (t,)
    repair_changes = {(0, 1, 2), (1, 2, 6), (1, 6, 8)}
    repair = EDGES ^ repair_changes
    assert all(edge_count(repair, q) in ALLOWED for q in QUARTETS)
    assert sorted(sum(i in HEAVY for i in t) for t in repair_changes) == [0, 1, 2]
    result = {
        'vertices': list(VERTICES), 'light_vertices': list(LIGHT), 'heavy_vertices': list(HEAVY),
        'edges': [name(t) for t in sorted(EDGES)], 'edge_count': len(EDGES),
        'quartet_edge_count_histogram': dict(sorted(Counter(edge_count(EDGES,q) for q in QUARTETS).items())),
        'unique_bad_quartet': name(LIGHT), 'fixed_boundary_triples': len(BOUNDARY),
        'per_light_pair_surviving_heavy_subsets': {name(p): [name(sorted(s)) for s in choices[i]]
            for i,p in enumerate(PAIRS)}, 'two_light_triple_assignments': 108,
        'pair_assignments_with_no_inner_completion': rejected_pair_assignments,
        'inner_triple_order': [name(t) for t in INNER],
        'completions_clean_off_the_light_quartet': dict(sorted(complete_patterns.items())),
        'inner_flip_forces_one_heavy_edit': {k: k + str(v) for k,v in forcing.items()},
        'exact_repair_toggles': sorted(name(t) for t in repair_changes),
        'completely_clean_extensions': 0, 'independent_direct_assignments_tested': 108 * 16,
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    encoded = json.dumps(result, indent=2, sort_keys=True) + '\n'
    Path(__file__).with_suffix('.json').write_text(encoded)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
