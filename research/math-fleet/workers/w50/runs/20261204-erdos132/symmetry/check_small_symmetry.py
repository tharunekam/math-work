"""Check small centrally symmetric configurations using exact integer squared distances."""
from collections import Counter
from itertools import combinations
import hashlib
import json


def squared(metric, x, y):
    a, b, c = metric
    u, v = x[0] - y[0], x[1] - y[1]
    return a*u*u + 2*b*u*v + c*v*v


def scan(metric):
    # One representative of each antipodal pair in the 5-by-5 lattice patch.
    pairs = [(x, y) for x in range(3) for y in range(-2, 3) if x > 0 or y > 0]
    size_hist = Counter()
    total = 0
    qualifying = 0
    max_only = 0
    four_examples = 0
    distance_tests = 0
    signature = hashlib.sha256()
    for mask in range(1 << len(pairs)):
        sites = []
        for i, (x, y) in enumerate(pairs):
            if mask & (1 << i):
                sites.extend(((x, y), (-x, -y)))
        for center in (False, True):
            A = sites + ([(0, 0)] if center else [])
            n = len(A)
            counts = Counter(squared(metric, x, y) for x, y in combinations(A, 2))
            antipodal = {squared(metric, x, (-x[0], -x[1])) for x in sites}
            odd_lengths = {d for d, count in counts.items() if count % 2}
            assert odd_lengths <= antipodal
            only = set(counts) <= antipodal
            if only:
                max_only = max(max_only, n)
                four_examples += int(n == 4)
                assert n <= 4
            rare = sum(count <= n for count in counts.values())
            if n >= 6 and n % 2 == 0 and len(counts) >= n//2:
                qualifying += 1
                assert rare >= 2
            if n >= 5:
                size_hist[n, rare] += 1
            total += 1
            distance_tests += n*(n-1)//2
            signature.update(json.dumps([mask, center, sorted(counts.items())],
                                        separators=(',', ':')).encode() + b'\n')
    return dict(metric=metric, configurations=total, unordered_pairs_evaluated=distance_tests,
                eligible_even_sets=qualifying, max_sites_with_only_antipodal_lengths=max_only,
                four_site_sharp_examples=four_examples, histogram={f'{n},{r}': v for (n,r),v in sorted(size_hist.items())},
                all_spectra_sha256=signature.hexdigest())


if __name__ == '__main__':
    metrics = [(1,0,1), (1,0,3), (2,1,3), (3,1,7)]
    results = [scan(M) for M in metrics]
    assert results[1]['four_site_sharp_examples'] > 0
    print(json.dumps(dict(method='Exhaustive antipodal subsets of a 5-by-5 lattice in each integer positive-definite metric, with and without the center.', results=results), sort_keys=True, indent=2))
