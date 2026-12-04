"""Independent exact audit of checkpoint 0128, C77 seed 931, nine free slots."""

import argparse
import hashlib
import json
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path


PACK = Path(__file__).resolve().parents[1] / 'input/caps/bridge-pack-77.jsonl'
BULK = [(5, 9), (10, 4), (17, -3), (22, -8), (8, 2), (-1, 11), (-4, 14), (-13, 23)]


def is_zero_function(edges):
    """Exact rational interpolation, independent of the owner's residue checker."""
    def label(offset, top):
        return top - offset if offset >= 0 else -offset

    # The common denominator has degree at most this sum. Every summand
    # is proper, so its numerator after clearing denominators has smaller degree.
    degree = sum(1 if a >= 0 and b >= 0 else 2 for a, b in edges)
    start = 1 + 2 * max(abs(x) for edge in edges for x in edge)
    for top in range(start, start + degree):
        value = sum(Fraction(1, label(a, top) ** 2 - label(b, top) ** 2)
                    for a, b in edges)
        if value:
            return False
    return True


def source_data():
    records = [json.loads(line) for line in PACK.read_text().splitlines()]
    row, = [r for r in records if r['C'] == 77 and r['seed'] == 931 and r['remaining'] == 9]
    frozen = [tuple(edge) for edge in row['edges']]
    assert row['cycles'] == 0 and is_zero_function(frozen)
    roof = row['C'] + 5
    available = [set(range(roof + 1)), set(range(roof + 1))]
    for j in range(4):
        for a, b in BULK:
            for direction, offset in enumerate((a, b)):
                u = row['C'] + 8 * j - offset
                if u <= roof:
                    available[direction].remove(u)
    # j >= 4 never meets the roof because every endpoint in BULK is <= 23.
    assert row['C'] + 32 - max(max(edge) for edge in BULK) > roof
    for edge in frozen:
        for direction, u in enumerate(edge):
            if u >= 0:
                available[direction].remove(u)
    assert {(u, d) for d, slots in enumerate(available) for u in slots} == {
        tuple(pair) for pair in row['missing']}
    return frozen, sorted(available[0]), sorted(available[1])


def audit():
    frozen, outs, ins = source_data()
    by_size = {}
    for size in range(1, len(ins) + 1):
        totals = []
        for sources in combinations(outs, size):
            for targets in permutations(ins, size):
                if any(x == y for x, y in zip(sources, targets)):
                    continue
                totals.append(sum(Fraction(1, y - x) for x, y in zip(sources, targets)))
        assert 0 not in totals
        by_size[size] = {'count': len(totals), 'zero_count': totals.count(0),
                         'minimum_absolute_sum': str(min(map(abs, totals)))}

    # Count the claimed three-bridge slot configurations using a second
    # traversal independent of the cardinality-wise matching enumeration.
    three = {'all_high_slots_filled': 0, 'high_source_and_sink': 0}
    conventions = [(None, None)] + [(s, t) for s, t in product(ins, outs) if s != t]
    for source, sink in conventions:
        free_outs = set(outs) - {sink}
        free_ins = set(ins) - {source}
        for high_to_low in combinations(sorted(free_outs), 2):
            for low_to_high in free_ins:
                hh_sources = sorted(free_outs - set(high_to_low))
                for hh_targets in permutations(free_ins - {low_to_high}):
                    assert len(hh_sources) == len(hh_targets)
                    if any(x == y for x, y in zip(hh_sources, hh_targets)):
                        continue
                    assert sum(Fraction(1, y-x) for x, y in zip(hh_sources, hh_targets))
                    mode = 'all_high_slots_filled' if source is None else 'high_source_and_sink'
                    three[mode] += 1
    print(json.dumps({'partial_pack_sha256': hashlib.sha256(PACK.read_bytes()).hexdigest(),
                      'frozen_edges': len(frozen), 'exact_zero_by_interpolation': True,
                      'outgoing': outs, 'incoming': ins, 'partial_high_matchings': by_size,
                      'three_bridge_configurations': three}, indent=2))


def check_candidate(path):
    """Reject a candidate outside the claimed domain or with nonzero cap cost."""
    frozen, outs, ins = source_data()
    candidate = json.loads(path.read_text())
    full = [tuple(e) for e in candidate['edges']]
    assert set(frozen) <= set(full), 'a required frozen edge was changed'
    assert len(set(full)) == len(full), 'repeated edge'
    assert len({a for a, _ in full}) == len({b for _, b in full}) == len(full), 'invalid degree'
    assert all(a != b and max(a,b) >= 0 for a,b in full), 'loop or low-low edge'
    extra = set(full) - set(frozen)
    forward = [b for a,b in extra if b < 0]
    backward = [a for a,b in extra if a < 0]
    assert len(forward) == 2 and len(backward) == 1 and min(forward+backward) < -24
    source, sink = candidate['source'], candidate['sink']
    assert (source is None and sink is None) or (source in ins and sink in outs and source != sink)
    assert {a for a,b in extra if a >= 0} == set(outs) - {sink}
    assert {b for a,b in extra if b >= 0} == set(ins) - {source}
    assert is_zero_function(full), 'the cap cost is nonzero as a rational function'
    # The exhaustive obstruction proves this branch unreachable on the frozen seed.
    raise RuntimeError('candidate contradicts the exhaustive obstruction; audit inputs')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--candidate', type=Path)
    args = parser.parse_args()
    if args.candidate:
        check_candidate(args.candidate)
    else:
        audit()
