"""Replay the complete local domains and all integer separation certificates."""
import argparse
import hashlib
import itertools
import json
from math import comb
from pathlib import Path

from pair_model import build

ROOT = Path(__file__).resolve().parent
PAIRS = tuple(itertools.combinations(range(4), 2))
TRIPLES = tuple(itertools.combinations(range(4), 3))


def ordinary(rows, triple):
    return not any(all(rows[centre] >> other & 1 for other in triple if other != centre)
                   for centre in triple)


def admissible(rows):
    return all(any(not ordinary(rows, triple)
                   for triple in itertools.combinations(quadruple, 3))
               for quadruple in itertools.combinations(range(len(rows)), 4))


def relabel(rows, permutation):
    result = [0] * len(rows)
    for centre, row in enumerate(rows):
        result[permutation[centre]] = sum(1 << permutation[other]
                                        for other in range(len(rows)) if row >> other & 1)
    return tuple(result)


def local_domains():
    representatives = set()
    for choices in itertools.product(range(3), repeat=6):
        rows = [0] * 4
        for (left, right), direction in zip(PAIRS, choices):
            if direction:
                centre, other = (left, right) if direction == 1 else (right, left)
                rows[centre] |= 1 << other
        if sum(ordinary(rows, triple) for triple in TRIPLES) == 3:
            representatives.add(min(relabel(rows, permutation)
                                    for permutation in itertools.permutations(range(4))))
    result = []
    checked_pairs = 0
    for index, rows in enumerate(sorted(representatives)):
        ordinary_degrees = [sum(vertex in triple and ordinary(rows, triple) for triple in TRIPLES)
                            for vertex in range(4)]
        distinguished = ordinary_degrees.index(3)
        attachments = []
        for choices in itertools.product(range(3), repeat=4):
            extended = list(rows) + [0]
            for vertex, direction in enumerate(choices):
                if direction == 1:
                    extended[vertex] |= 16
                if direction == 2:
                    extended[4] |= 1 << vertex
            if not admissible(extended):
                continue
            link = [list(pair) for pair in PAIRS if ordinary(extended, (*pair, 4))]
            degrees = [sum(vertex in pair for pair in link) for vertex in range(4)]
            if not 2 <= len(link) <= 4 or degrees[distinguished] > len(link) - 1:
                continue
            attachments.append({
                'incoming': sum(1 << vertex for vertex in range(4) if extended[vertex] >> 4 & 1),
                'outgoing': extended[4],
                'ordinary_link': link,
                'degree': degrees,
            })
        for first, second in itertools.combinations_with_replacement(attachments, 2):
            for direction in range(3):
                full = list(rows) + [first['outgoing'], second['outgoing']]
                for vertex in range(4):
                    full[vertex] |= ((first['incoming'] >> vertex & 1) << 4)
                    full[vertex] |= ((second['incoming'] >> vertex & 1) << 5)
                if direction == 1:
                    full[4] |= 32
                if direction == 2:
                    full[5] |= 16
                forbidden = first['incoming'] & second['incoming']
                if direction:
                    forbidden |= (first if direction == 1 else second)['outgoing']
                expected = 15 ^ forbidden
                actual = sum(1 << vertex for vertex in range(4) if ordinary(full, (vertex, 4, 5)))
                assert actual == expected
                common = set(map(tuple, first['ordinary_link'])) & set(map(tuple, second['ordinary_link']))
                pair_allowed = all(not (expected >> left & expected >> right & 1) for left, right in common)
                assert pair_allowed == admissible(full)
                checked_pairs += 1
        result.append({'index': index, 'rows': list(rows), 'ordinary_degrees': ordinary_degrees,
                       'attachments': attachments})
    return result, checked_pairs


def support_catalogue():
    words = (ROOT / 'ordinary75.txt').read_text().splitlines()
    triples = tuple(itertools.combinations(range(10), 3))
    patterns = {}
    for index, word in enumerate(words):
        assert len(word) == len(triples) and word.count('1') == 75
        edges = [triple for triple, value in zip(triples, word) if value == '1']
        degrees = [sum(vertex in triple for triple in edges) for vertex in range(10)]
        for centre in range(10):
            link = [sum(1 << vertex for vertex in triple if vertex != centre)
                    for triple in edges if centre in triple]
            assert all(any(pair & destinations == pair for pair in link)
                       for subset in itertools.combinations([v for v in range(10) if v != centre], 5)
                       for destinations in [sum(1 << vertex for vertex in subset)])
        if max(degrees) <= 23:
            small = degrees.count(21)
            assert sorted(degrees) == [21] * small + [22] * (5 - 2 * small) + [23] * (5 + small)
            patterns.setdefault(small, []).append(index)
    assert len(words) == 20 and {key: len(value) for key, value in patterns.items()} == {0: 4, 1: 5, 2: 1}
    return patterns


def replay(certificates_name):
    domains, checked_pairs = local_domains()
    recorded = json.loads((ROOT / 'types.json').read_text())
    for actual, expected in zip(domains, recorded):
        assert all(actual[key] == expected[key] for key in actual)
    assert len(domains) == len(recorded) == 15
    patterns = support_catalogue()
    certificates = json.loads((ROOT / certificates_name).read_text())
    assert {(record['index'], record['small']) for record in certificates} == set(itertools.product(range(15), range(3)))
    assert len(certificates) == 45
    gaps = []
    for record in certificates:
        rows, maxima = build(domains[record['index']], record['small'])
        coefficients = [0] * len(maxima)
        right = 0
        assert record.get('certificate')
        used = set()
        for row_index, multiplier in record['certificate']:
            assert row_index not in used and isinstance(multiplier, int) and multiplier > 0
            used.add(row_index)
            row, bound = rows[row_index]
            assert isinstance(bound, int)
            right += multiplier * bound
            for column, value in row.items():
                assert isinstance(value, int)
                coefficients[column] += multiplier * value
        lower = sum(min(value, 0) * maximum for value, maximum in zip(coefficients, maxima))
        assert lower > right and lower - right == record['gap']
        gaps.append(lower - right)
    return {
        'four_point_types': len(domains),
        'attachments': sum(len(entry['attachments']) for entry in domains),
        'independent_six_point_tests': checked_pairs,
        'support_patterns': patterns,
        'integer_certificates': len(gaps),
        'smallest_integer_gap': min(gaps),
        'sources': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                    for name in ('pair_model.py', 'verify_pairs.py', 'types.json', certificates_name)},
        'exit': 0,
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--certificates', default='pair-certificates.json')
    arguments = parser.parse_args()
    print(json.dumps(replay(arguments.certificates), indent=2))
