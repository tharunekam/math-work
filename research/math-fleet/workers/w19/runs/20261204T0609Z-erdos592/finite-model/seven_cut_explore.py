"""Search the first unchecked static profile layer after the seven/six bound.

Each candidate returned by the search is replayed against the two physical
profiles. The checked Lean templates decide the three displayed analytic
families. This exploratory receipt does not certify the next bound in Lean.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import hashlib
import itertools
import json
from pathlib import Path
from six_cut_residual_inventory import route
from height_schedule import solve, verify


def examine(prefix):
    counts = Counter()
    stream = hashlib.sha256()
    longest = 0
    misses = []
    for tail in itertools.product(range(1, 4), repeat=4):
        left = prefix + tail
        for right in itertools.product(range(1, 4), repeat=5):
            family = route(left, right)
            counts[family] += 1
            if family != 'residual':
                continue
            word, _ = solve(left, right, height=3)
            if word is None:
                misses.append([left, right])
                continue
            verify(left, right, 3, word)
            stream.update((json.dumps([left, right, word], separators=(',', ':')) + '\n').encode())
            longest = max(longest, len(word))
    return {'left_prefix': list(prefix), 'counts': dict(counts), 'no_witness': misses,
            'longest_word': longest, 'witness_sha256': stream.hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--workers', type=int, default=2)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for result in pool.map(examine, itertools.product(range(1, 4), repeat=2)):
            prefix = ''.join(map(str, result['left_prefix']))
            (args.out / (prefix + '.json')).write_text(json.dumps(result, indent=2) + '\n')
            print(prefix, result['counts'], 'unresolved', len(result['no_witness']), flush=True)


if __name__ == '__main__':
    main()
