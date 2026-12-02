#!/usr/bin/env python3
"""Improve finite Pell search filters by exact two-coordinate local descent.

This optimizes only a heuristic search distribution. It is neither a covering
proof nor a proof of the conjecture. Previously scanned residue classes are
excluded exactly when the input records use the same modulus.
"""
import argparse
import hashlib
import itertools
import json
import math
import random
import time
from pathlib import Path

from pell_cover import crt, shifts_through
from prepare_scan import prepare_records


def improve(record, starts, passes, seed):
    rng = random.Random(seed)
    shifts = shifts_through(record['upper_bound'], record['n_parity'], positive_indices=True)
    full = (1 << len(shifts)) - 1
    prior = {tuple(zip(p['moduli'], p['residues'])) for p in record['patterns']}
    cache, found = {}, {}
    initial_best = min(p['unfiltered_shift_count'] for p in record['patterns'])
    for ordinal, original in enumerate(record['patterns'][:starts]):
        primes = tuple(q for q in original['moduli'] if q != 2)
        if primes not in cache:
            groups = {}
            for q in primes:
                buckets = {}
                for i, x in enumerate(shifts):
                    buckets[x % q] = buckets.get(x % q, 0) | (1 << i)
                groups[q] = buckets
            cache[primes] = groups
        groups = cache[primes]
        residues = {q: a for q, a in zip(original['moduli'], original['residues']) if q != 2}
        masks = {q: groups[q].get(residues[q], 0) for q in primes}
        pairs = list(itertools.combinations(primes, 2))
        for iteration in range(passes):
            changed = False
            rng.shuffle(pairs)
            for q, r in pairs:
                others = 0
                for p, mask in masks.items():
                    if p != q and p != r:
                        others |= mask
                uncovered = full ^ others
                best = ((masks[q] | masks[r]) & uncovered).bit_count()
                choice = None
                # Each pair update is globally optimal with the other residues fixed.
                r_choices = [(a, mask & uncovered) for a, mask in groups[r].items()]
                for aq, mq in groups[q].items():
                    covered_q = mq & uncovered
                    left = uncovered ^ covered_q
                    gain_q = covered_q.bit_count()
                    for ar, mr in r_choices:
                        gain = gain_q + (mr & left).bit_count()
                        if gain > best:
                            best, choice = gain, (aq, ar)
                if choice is not None:
                    residues[q], residues[r] = choice
                    masks[q] = groups[q][residues[q]]
                    masks[r] = groups[r][residues[r]]
                    changed = True
            if not changed:
                break
        moduli = [2, *primes]
        chosen = [record['n_parity'], *(residues[q] for q in primes)]
        key = tuple(zip(moduli, chosen))
        if key in prior or key in found:
            continue
        covered = 0
        for m in masks.values():
            covered |= m
        survivors = [s for i, s in enumerate(shifts) if not ((covered >> i) & 1)]
        value, modulus = crt(chosen, moduli)
        assert len(survivors) <= original['unfiltered_shift_count']
        found[key] = {'residues': chosen, 'moduli': moduli, 'crt_value': value,
                      'crt_modulus': modulus, 'unfiltered_shift_count': len(survivors),
                      'unfiltered_shifts': survivors,
                      'heuristic_prime_exposure': len(survivors) * math.prod(q / (q-1) for q in moduli)}
        if ordinal % 32 == 0:
            print(json.dumps({'parity': record['n_parity'], 'start': ordinal,
                              'new_patterns': len(found), 'best_survivors': min(p['unfiltered_shift_count'] for p in found.values())}), flush=True)
    new_record = {k: v for k, v in record.items() if k != 'patterns'}
    new_record['patterns'] = sorted(found.values(), key=lambda p: p['heuristic_prime_exposure'])
    new_record['method'] = 'exact two-coordinate local descent; global optimum not claimed'
    new_record['prior_best_survivors'] = initial_best
    new_record['starts'] = min(starts, len(record['patterns']))
    new_record['passes_limit'] = passes
    new_record['seed'] = seed
    return new_record


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', type=Path)
    p.add_argument('--lower', type=int, required=True)
    p.add_argument('--starts', type=int, default=128)
    p.add_argument('--passes', type=int, default=6)
    p.add_argument('--output', type=Path, required=True)
    a = p.parse_args()
    assert __debug__
    original = json.loads(a.input.read_text())
    assert all(r.get('indices_lower_bound') == 1 for r in original)
    start = time.monotonic()
    records = [improve(r, a.starts, a.passes, 64265167 + r['n_parity']) for r in original]
    upper = records[0]['upper_bound']
    scan_input, summaries = prepare_records(records, a.lower, upper)
    a.output.with_suffix('.filters.json').write_text(json.dumps(records, separators=(',', ':')) + '\n')
    a.output.with_suffix('.txt').write_text(scan_input)
    metadata = {'lower': str(a.lower), 'upper': str(upper), 'elapsed_seconds': time.monotonic() - start,
                'new_patterns': [len(r['patterns']) for r in records],
                'prior_best_survivors': [r['prior_best_survivors'] for r in records],
                'new_best_survivors': [min((x['unfiltered_shift_count'] for x in r['patterns']), default=None) for r in records],
                'maximum_progression_visits': sum((upper-a.lower)//x['crt_modulus']+1 for r in records for x in r['patterns']),
                'prior_input_sha256': hashlib.sha256(a.input.read_bytes()).hexdigest(),
                'scan_input_sha256': hashlib.sha256(scan_input.encode()).hexdigest(),
                'duplicate_residue_classes_from_input': 0,
                'scope': 'Private finite candidate-generation heuristic. No counterexample or proof.'}
    a.output.with_suffix('.preparation.json').write_text(json.dumps(metadata, indent=2)+'\n')
    print(json.dumps(metadata), flush=True)


if __name__ == '__main__':
    main()
