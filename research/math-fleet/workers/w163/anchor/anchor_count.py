"""Exact signed-triple compatibility counts for the ordered pair-anchor model."""

import argparse
import hashlib
import itertools
import json
import math
import random
from fractions import Fraction


def sign_masks(n, model, seed):
    """Bit z of row (x,y) is s(x,y,z). The first successor is normalized to zero."""
    generator = random.Random(seed)
    table = {}
    gaps = {}
    for x, y in itertools.combinations(range(n - 1), 2):
        if model == "random":
            row = generator.getrandbits(n)
        elif model == "gaps":
            row = 0
            for z in range(y + 1, n):
                key = (y - x, z - y)
                if key not in gaps:
                    gaps[key] = generator.getrandbits(1)
                row |= gaps[key] << z
        elif model == "constant":
            row = 0
        else:
            raise ValueError(model)
        available = ((1 << n) - 1) ^ ((1 << (y + 1)) - 1)
        if row & (1 << (y + 1)):
            row = ~row
        table[x, y] = row & available
    return table


def compatible_count(table, n, k):
    if not 3 <= k <= n:
        raise ValueError("require 3 <= k <= n")

    def extend(prefix, eligible):
        need = k - len(prefix)
        if need == 1:
            return eligible.bit_count()
        total = 0
        while eligible.bit_count() >= need:
            bit = eligible & -eligible
            z = bit.bit_length() - 1
            eligible ^= bit
            suffix = eligible
            if len(prefix) >= 2:
                y = prefix[-1]
                for x in prefix[:-1]:
                    row = table[x, y]
                    suffix &= row if row & bit else ~row
            total += extend((*prefix, z), suffix)
        return total

    return extend((), (1 << n) - 1)


def brute_count(table, n, k):
    def compatible(vertices):
        for x, y in itertools.combinations(vertices[:-1], 2):
            signs = {(table[x, y] >> z) & 1 for z in vertices if z > y}
            if len(signs) > 1:
                return False
        return True

    return sum(compatible(v) for v in itertools.combinations(range(n), k))


def audit():
    """Check every normalized table for N=5 and sum over every orientation."""
    n = 5
    pairs = list(itertools.combinations(range(n - 1), 2))
    free = [(x, y, z) for x, y, z in itertools.combinations(range(n), 3) if z != y + 1]
    checks = 0
    for pattern in range(1 << len(free)):
        table = dict.fromkeys(pairs, 0)
        for i, (x, y, z) in enumerate(free):
            table[x, y] |= ((pattern >> i) & 1) << z
        for k in range(3, n + 1):
            observed = compatible_count(table, n, k)
            assert observed == brute_count(table, n, k)
            monochrome = 0
            for orientation in range(1 << len(pairs)):
                flips = {pair: (orientation >> i) & 1 for i, pair in enumerate(pairs)}
                for vertices in itertools.combinations(range(n), k):
                    colors = {((table[x, y] >> z) & 1) ^ flips[x, y]
                              for x, y, z in itertools.combinations(vertices, 3)}
                    monochrome += len(colors) == 1
            assert monochrome == observed * (1 << (len(pairs) + 1 - math.comb(k - 1, 2)))
            checks += 1
    for n in (7, 9, 12):
        for model in ("random", "gaps", "constant"):
            for seed in range(3):
                table = sign_masks(n, model, seed)
                for k in range(3, min(n, 7) + 1):
                    assert compatible_count(table, n, k) == brute_count(table, n, k)
                    checks += 1
    return checks


def run(n, k, model, seed):
    table = sign_masks(n, model, seed)
    count = compatible_count(table, n, k)
    d = math.comb(k - 1, 2)
    expected_random = Fraction(math.comb(n, k), 1 << (math.comb(k, 3) - d))
    signature = json.dumps([[x, y, row] for (x, y), row in sorted(table.items())],
                           separators=(",", ":")).encode()
    return {"n": n, "k": k, "model": model, "seed": seed,
            "normalized_table_sha256": hashlib.sha256(signature).hexdigest(),
            "compatible_sets": count, "independent_signs_mean_compatible_sets": str(expected_random),
            "mean_monochromatic_sets_over_orientations": str(Fraction(count, 1 << (d - 1))),
            "strict_sufficiency_passes": count < 1 << (d - 1)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--n", type=int, default=24)
    parser.add_argument("--k", type=int, default=5)
    parser.add_argument("--model", choices=("gaps", "random", "constant"), default="gaps")
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    if args.audit:
        print(json.dumps({"audit_checks": audit()}))
    else:
        print(json.dumps(run(args.n, args.k, args.model, args.seed), indent=2))
