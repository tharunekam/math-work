"""Independently compute the near-prime factorial moments on the stated intervals."""
import argparse
import json
import math
from pathlib import Path
import numpy as np


def census(X, H, cutoffs):
    first, high = X + 1 - max(cutoffs), X + H
    limit = math.isqrt(high)
    base = np.ones(limit + 1, dtype=bool)
    base[:2] = False
    sieve = np.ones(high - first + 1, dtype=bool)
    for p in range(2, limit + 1):
        if not base[p]:
            continue
        if p*p <= limit:
            base[p*p::p] = False
        start = max(p*p, -(-first//p)*p)
        sieve[start-first::p] = False
    fib = [0,1]
    while fib[-1] <= max(cutoffs):
        fib.append(fib[-1]+fib[-2])
    shifts = sorted({x+y*y for x in fib[2:] for y in fib[2:]
                     if x+y*y <= max(cutoffs) and (x%2 or y%2)})
    counts = np.zeros(H, dtype=np.uint16)
    j, results = 0, []
    for R in cutoffs:
        while j < len(shifts) and shifts[j] <= R:
            lo = X+1-shifts[j]-first
            counts += sieve[lo:lo+H]
            j += 1
        parities = []
        for p in (0,1):
            items = counts[(p-(X+1))%2::2]
            occupied = repeated = incidences = pairs = largest = 0
            for k in range(0,len(items),65536):
                rows = items[k:k+65536].astype(np.int64)
                occupied += int(np.count_nonzero(rows))
                repeated += int(np.count_nonzero(rows > 1))
                incidences += int(rows.sum())
                pairs += int((rows*(rows-1)).sum())
                largest = max(largest,int(rows.max()))
            parities.append(dict(parity=p,eligible_shifts=sum((u+1)%2==p for u in shifts[:j]),
                                 inputs=len(items),occupied=occupied,at_least_two=repeated,
                                 incidences=incidences,ordered_distinct_pairs=pairs,
                                 max_multiplicity=largest))
        results.append(dict(cutoff=R,parities=parities))
    missing = np.flatnonzero(counts == 0).astype(np.int64) + X + 1
    return int(sieve.sum()), results, missing


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipt',type=Path)
    parser.add_argument('--missing-directory',type=Path)
    args = parser.parse_args()
    for window in json.loads(args.receipt.read_text())['windows']:
        total, rows, missing = census(window['X'],window['H'],[x['cutoff'] for x in window['results']])
        assert total == window['number_of_primes_in_sieve']
        assert all(x['cutoff']==y['cutoff'] and x['parities']==y['parities']
                   for x,y in zip(rows,window['results'],strict=True))
        assert len(missing)==window['unrepresented_below_largest_cutoff']
        assert missing[:50].tolist()==window['first_fifty_controls']
        if args.missing_directory:
            args.missing_directory.mkdir(parents=True,exist_ok=True)
            (args.missing_directory / f"{window['X']}.txt").write_text(
                ''.join(f'{n}\n' for n in missing))
        print(window['X'],window['H'],len(missing),'all four cutoffs matched',flush=True)
