"""Audit frozen C=77 upper-cap completions with two outward and one inward low bridge."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
SEED_PATH = ROOT / 'input' / 'caps' / 'bridge-pack-77.jsonl'
PACKET = [(5, 9), (10, 4), (17, -3), (22, -8), (8, 2), (-1, 11), (-4, 14), (-13, 23)]


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def frozen_seed():
    manifest = json.loads((ROOT / 'input' / 'manifest.json').read_text())
    expected = next(row['blob'] for row in manifest['files'] if row['path'] == 'caps/bridge-pack-77.jsonl')
    data = SEED_PATH.read_bytes()
    assert git_blob(data) == expected
    selected = [s for line in data.splitlines() if (s := json.loads(line))['seed'] == 931
                and s['C'] == 77 and s['remaining'] == 9 and s['cycles'] == 0]
    assert len(selected) == 1
    return selected[0], expected


def pole_table(edges):
    coeff = defaultdict(Fraction)
    for a, b in edges:
        if min(a, b) >= 0:
            coeff[Fraction(a + b, 2)] += Fraction(1, 2 * (b - a))
        else:
            assert (a < 0) != (b < 0)
            u, ell, sign = (a, -b, 1) if b < 0 else (b, -a, -1)
            coeff[u + ell] += Fraction(sign, 2 * ell)
            coeff[u - ell] -= Fraction(sign, 2 * ell)
    return {p: q for p, q in coeff.items() if q}


def derive_slots(row):
    cap = row['C']
    roof = cap + 5
    # When j >= 4, the smallest offset is C+32-23, strictly above the roof.
    assert cap + 8 * 4 - max(max(pair) for pair in PACKET) > roof
    occupied = { (cap + 8 * j - vertex, direction) for j in range(4)
                for pair in PACKET for direction, vertex in enumerate(pair)
                if 0 <= cap + 8 * j - vertex <= roof }
    cap_slots = [(vertex, direction) for pair in row['edges']
                 for direction, vertex in enumerate(pair) if vertex >= 0]
    assert len(set(cap_slots)) == len(cap_slots) and not set(cap_slots) & occupied
    missing = set(product(range(roof + 1), (0, 1))) - occupied - set(cap_slots)
    assert missing == {tuple(slot) for slot in row['missing']}
    return ([x for x, d in sorted(missing) if d == 0], [x for x, d in sorted(missing) if d == 1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    row, blob = frozen_seed()
    assert not pole_table(row['edges'])
    outs, ins = derive_slots(row)
    choices = [('both_low', None, None)] + [('both_high', source, sink)
                                            for source, sink in product(ins, outs) if source != sink]
    counts = {mode: Counter() for mode, _, _ in choices}
    survivors = []
    minimum_residual = None
    for mode, source, sink in choices:
        stats = counts[mode]
        stats['endpoint_pairs'] += 1
        open_out = set(outs) - {sink}
        open_in = set(ins) - {source}
        for forward in combinations(sorted(open_out), 2):
            starts = sorted(open_out - set(forward))
            for reverse in sorted(open_in):
                for ends in permutations(sorted(open_in - {reverse})):
                    stats['permutations_before_self_loop_filter'] += 1
                    high = list(zip(starts, ends, strict=True))
                    if any(a == b for a, b in high):
                        stats['self_loop'] += 1
                        continue
                    stats['loop_free_matchings'] += 1
                    # Every high→low or low→high pair contributes opposite residues of equal size.
                    # Thus no choice of low labels can change the sum of the residues of high-high edges.
                    total = sum((Fraction(1, 2 * (b - a)) for a, b in high), Fraction(0))
                    assert total == sum(pole_table(high).values())
                    if minimum_residual is None or abs(total) < minimum_residual:
                        minimum_residual = abs(total)
                    if total == 0:
                        survivors.append({'source': source, 'sink': sink, 'forward': forward,
                                          'reverse': reverse, 'high_high': high})
                        stats['zero_residue_sum'] += 1
                    else:
                        stats['nonzero_residue_sum'] += 1
    report = {
        'input_git_blob': blob, 'seed': 931, 'C': 77, 'frozen_edges': len(row['edges']),
        'missing_out': outs, 'missing_in': ins,
        'scope': 'All frozen seed edges; exactly two additional high-to-low and one low-to-high bridges; at least one added low label greater than 24.',
        'endpoint_conventions': 'Both global endpoints on low side, or choose distinct high source/sink using missing incoming/outgoing slots.',
        'counts': {key: {**value, 'zero_residue_sum': value['zero_residue_sum']} for key, value in counts.items()},
        'minimum_absolute_nonzero_sum_of_high_residues': str(minimum_residual),
        'matching_survivors': survivors,
        'conclusion': ('No completion in the assigned domain: the frozen edges have zero residues; every permitted high-high matching has nonzero total residue, while every long edge has total residue zero.' if not survivors else 'Residue survivors require further verification.'),
    }
    out = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.write_text(out)
    print(out, end='')


if __name__ == '__main__':
    main()
