"""Replay the bounded-denominator lower bound on actual projective translation fibers."""
from collections import deque
from math import gcd
from pathlib import Path
import argparse
import json

# Rational upper bound for ((3 + sqrt(13)) / 2) ** (1 / 4).
NUM = 134809273457874
DEN = 10**14
assert NUM**8 - 3 * NUM**4 * DEN**4 - DEN**8 > 0


def matrix_replay(n):
    def canon(v):
        v = tuple(t % n for t in v)
        return min(v, tuple((-t) % n for t in v))

    one = canon((1, 0, 0, 1))
    dist = {one: 0}
    queue = deque([one])
    while queue:
        g = queue.popleft()
        a, b, c, e = g
        neighbors = ((b, -a, e, -c), (a, a + b, c, c + e),
                     (a, b - a, c, e - c))
        for w in neighbors:
            x = canon(w)
            if x not in dist:
                dist[x] = dist[g] + 1
                queue.append(x)
    line = [dist[canon((1, k, 0, 1))] for k in range(n)]
    return line, len(dist), max(dist.values())


def replay(records, independent):
    checks = 0
    exact = 0
    largest_gain = [0, None]
    examples = {}
    for row in records:
        n = row["n"]
        lengths = row["translation_distances"]
        D = row["diameter"]
        assert len(lengths) == n and lengths[0] == 0
        assert all(lengths[k] == lengths[-k] for k in range(n))
        if n in independent:
            assert matrix_replay(n) == (lengths, row["quotient_order"], D)
        num_pow = [NUM**(L + 1) for L in range(D + 1)]
        den_pow = [DEN**(L + 1) for L in range(D + 1)]
        certified = [0] * n
        half = [0] * n
        for q in range(2, 17):
            for p in range(1, q):
                if gcd(p, q) != 1:
                    continue
                for k, actual in enumerate(lengths):
                    residual = abs(q*k - p*n)
                    def excluded(L):
                        return (q*L < n - residual and
                                q*(2*q+residual)*num_pow[L] <
                                (n*n-2*q*q)*den_pow[L])
                    assert not excluded(actual), (n, p, q, k, actual)
                    checks += 1
                    bound = certified[k]
                    while bound < actual and excluded(bound):
                        bound += 1
                    certified[k] = bound
                    if q == 2:
                        half[k] = bound
        for k in range(n):
            if certified[k] == lengths[k]:
                exact += 1
            gain = certified[k] - half[k]
            if gain > largest_gain[0]:
                largest_gain = [gain, [n,k,half[k],certified[k],lengths[k]]]
        if n in (32,48,64,79,83,89,94,96):
            k = n//2
            examples[n] = [certified[k], lengths[k], max(lengths), D]
    return {"levels": [min(r["n"] for r in records), max(r["n"] for r in records)],
            "moduli": len(records), "quotient_vertices": sum(r["quotient_order"] for r in records),
            "translations": sum(r["n"] for r in records), 
            "inequality_checks": checks, "exact_certified_distances_including_zero": exact,
            "largest_gain_beyond_fraction_one_half": largest_gain,
            "examples_certified_antipode_actual_antipode_fibermax_diameter": examples,
            "independent_direct_matrix_replays": sorted(independent)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("data", type=Path)
    parser.add_argument("--all-matrices", action="store_true")
    args = parser.parse_args()
    records = [json.loads(s) for s in args.data.read_text().splitlines()]
    direct = set(range(3, 97)) if args.all_matrices else {3,4,5,8,9,12,16,25,32,48}
    result = replay(records, direct)
    result["fractions_per_level"] = sum(gcd(p,q) == 1 for q in range(2,17) for p in range(1,q))
    assert result["inequality_checks"] == result["fractions_per_level"]*result["translations"]
    print(json.dumps(result, sort_keys=True, indent=2))
