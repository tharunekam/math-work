"""Propose integer-weighted infeasibility certificates using a finite linear program."""

from argparse import ArgumentParser
from collections import defaultdict
from functools import reduce
from math import gcd, isqrt
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def primes_to(cutoff):
    return [p for p in range(2, cutoff + 1) if all(p % q for q in range(2, isqrt(p) + 1))]


def leaf(sites, free):
    groups = []
    for p in free:
        buckets = defaultdict(list)
        for i, n in enumerate(sites):
            buckets[n % p].append(i)
        groups.append(list(buckets.values()))

    def certificate(weights):
        weight_sum = sum(weights)
        limit = sum(max((sum(weights[i] for i in group) for group in bucket), default=0)
                    for bucket in groups)
        if weight_sum <= limit:
            return None
        common = reduce(gcd, weights, 0)
        return {"type": "weights", "sites": [[n, w // common] for n, w in zip(sites, weights) if w]}

    simple = certificate([1] * len(sites))
    if simple:
        return simple
    if not sites:
        return None
    count = len(sites)
    width = count + len(free)
    rows, columns, values = [], [], []
    num_rows = 0
    for k, bucket in enumerate(groups):
        for group in bucket:
            for i in group:
                rows.append(num_rows)
                columns.append(i)
                values.append(1)
            rows.append(num_rows)
            columns.append(count + k)
            values.append(-1)
            num_rows += 1
    constraints = csr_matrix((values, (rows, columns)), shape=(num_rows, width))
    objective = [0] * count + [1] * len(free)
    normalized = np.array([[1] * count + [0] * len(free)])
    proposal = linprog(objective, A_ub=constraints, b_ub=np.zeros(num_rows),
                       A_eq=normalized, b_eq=[1], bounds=(0, None), method="highs-ds")
    if not proposal.success or proposal.fun >= 1 - 1e-8:
        return None
    w = proposal.x[:count]
    for scale in [*range(1, 513), 1024, 4096, 16384, 65536, 10**6]:
        verified = certificate([max(0, round(scale * float(v))) for v in w])
        if verified:
            return verified
    return None


def solve(length, primes, fixed):
    sites = [n for n in range(1, length + 1) if all(n % p != r for p, r in fixed)]
    free = [p for p in primes if all(q != p for q, _ in fixed)]
    terminal = leaf(sites, free)
    if terminal:
        return terminal
    if not free:
        raise ValueError(f"An actual cover survived at {fixed}")
    p = free[0]
    return {"prime": p, "children": [solve(length, primes, fixed + [(p, r)]) for r in range(p)]}


def main():
    args = ArgumentParser()
    args.add_argument("cutoff", type=int)
    args.add_argument("length", type=int)
    args.add_argument("output", type=Path)
    config = args.parse_args()
    if config.cutoff < 5 or config.length < 2 or config.length % 2:
        raise ValueError("The parity reflection requires a positive even length and cutoff >= 5")
    primes = primes_to(config.cutoff)
    profiles = []
    for b in range(3):
        for c in range(5):
            fixed = [(2, 0), (3, b), (5, c)]
            profiles.append({"profile": [0, b, c], "tree": solve(config.length, primes, fixed)})
    payload = {"cutoff": config.cutoff, "length": config.length, "profiles": profiles}
    config.output.write_text(json.dumps(payload, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
