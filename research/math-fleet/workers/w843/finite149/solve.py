"""Find integer obstructions to covering 432 sites by one class per prime through 149.

HiGHS proposes nonnegative weights. The verifier uses exact integer sums for every
residue class. An inconclusive linear program always leads to a full residue split.
"""
import argparse
import gzip
import hashlib
import json
from math import gcd
import os
from pathlib import Path
import time

import numpy as np
from scipy import __version__ as scipy_version
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


PRIMES = tuple(p for p in range(2, 150) if all(p % q for q in range(2, int(p**0.5) + 1)))
WIDTH = 432


class Deadline(Exception):
    pass


def weighted_witness(sites, remaining, weights):
    divisor = 0
    for weight in weights:
        if not isinstance(weight, int) or weight < 0:
            raise ValueError("invalid integer weight")
        divisor = gcd(divisor, weight)
    if not divisor:
        return None
    weights = [weight // divisor for weight in weights]
    cost = 0
    for p in remaining:
        bins = [0] * p
        for site, weight in zip(sites, weights, strict=True):
            bins[site % p] += weight
        cost += max(bins)
    if sum(weights) <= cost:
        return None
    return {"type": "weights", "sites": [[n, w] for n, w in zip(sites, weights, strict=True) if w]}


def price(sites, remaining):
    count = len(sites)
    if not count:
        raise ValueError("a complete residue cover was found")
    uniform = weighted_witness(sites, remaining, [1] * count)
    if uniform:
        return uniform
    # One variable per site stores its weight. The final variables bound the
    # largest weight lying in a single residue class of each remaining prime.
    rows, columns, values = [], [], []
    number = 0
    for j, p in enumerate(remaining):
        groups = {}
        for i, site in enumerate(sites):
            groups.setdefault(site % p, []).append(i)
        for group in groups.values():
            rows.extend([number] * (len(group) + 1))
            columns.extend(group + [count + j])
            values.extend([1] * len(group) + [-1])
            number += 1
    rows.extend([number] * count)
    columns.extend(range(count))
    values.extend([1] * count)
    shape = (number + 1, count + len(remaining))
    A = coo_matrix((values, (rows, columns)), shape=shape).tocsr()
    rhs = np.zeros(number + 1)
    rhs[-1] = 1
    objective = np.concatenate((-np.ones(count), np.ones(len(remaining))))
    result = linprog(objective, A_ub=A, b_ub=rhs, bounds=(0, None), method="highs-ds")
    if not result.success or result.fun >= -1e-9:
        return None
    for scale in (128, 2048, 32768, 1048576, 67108864, 1000000000):
        weights = [max(0, int(round(scale * w))) for w in result.x[:count]]
        cert = weighted_witness(sites, remaining, weights)
        if cert:
            return cert
    return None


def pack(path, value):
    data = json.dumps(value, separators=(",", ":")).encode() + b"\n"
    tmp = path.with_suffix(path.suffix + ".part")
    tmp.write_bytes(gzip.compress(data, compresslevel=5, mtime=0))
    os.replace(tmp, path)
    return hashlib.sha256(data).hexdigest()


def solve(sites, depth, deadline):
    if time.monotonic() >= deadline:
        raise Deadline
    witness = price(sites, PRIMES[depth:])
    if witness:
        return witness
    if depth == len(PRIMES):
        raise ValueError("failed to certify a nonempty residue complement")
    p = PRIMES[depth]
    children = [solve([n for n in sites if n % p != r], depth + 1, deadline) for r in range(p)]
    return {"prime": p, "children": children}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=173)
    parser.add_argument("--seconds", type=int, default=3600)
    args = parser.parse_args()
    plan = json.loads(args.plan.read_bytes())
    if (plan["cutoff"] != 149 or plan["width"] != WIDTH or
            plan["fixed_primes"] != list(PRIMES[:5]) or len(plan["representatives"]) != 173):
        raise ValueError("invalid affine source-class plan")
    if not 0 <= args.start < args.stop <= 173 or args.seconds <= 0:
        raise ValueError("invalid range or wall-time budget")
    args.destination.mkdir(parents=True, exist_ok=True)
    # Independently generated exact certificates already establish all thirteen of
    # these LP instances. Exercise the installed numerical backend before scaling.
    base_sites = [n for n in range(1, WIDTH + 1) if all(n % p for p in PRIMES[:5])]
    numerical_preflight = []
    for r in range(13):
        sites = [n for n in base_sites if n % 13 != r]
        certificate = price(sites, PRIMES[6:])
        if certificate is None:
            raise ValueError(f"proposal backend failed the independently sealed residue {r}")
        numerical_preflight.append({"residue": r, "positive_weights": len(certificate["sites"])})
    (args.destination / "backend-preflight.json").write_text(
        json.dumps({"scipy": scipy_version, "known_positive_instances": numerical_preflight}, indent=2) + "\n"
    )
    deadline = time.monotonic() + args.seconds
    completed = {}
    unfinished = None
    for idx in range(args.start, args.stop):
        label = plan["representatives"][idx]
        profile = [0, *map(int, label.split("-"))]
        if len(profile) != 5 or any(not 0 <= r < p for r, p in zip(profile, PRIMES)):
            raise ValueError("invalid fixed residue")
        sites = [n for n in range(1, WIDTH + 1) if all(n % p != r for r, p in zip(profile, PRIMES))]
        partial = args.destination / ("segments-" + label)
        partial.mkdir(exist_ok=True)
        children = []
        try:
            for r in range(13):
                path = partial / f"r{r:02d}.json.gz"
                if path.exists():
                    node = json.loads(gzip.decompress(path.read_bytes()))
                else:
                    node = solve([n for n in sites if n % 13 != r], 6, deadline)
                    pack(path, node)
                children.append(node)
        except Deadline:
            unfinished = {"profile": label, "completed_residues_mod_13": len(children)}
            break
        item = {"cutoff": 149, "length": WIDTH, "profile": profile,
                "tree": {"prime": 13, "children": children}}
        completed[label] = pack(args.destination / (label + ".json.gz"), item)
        # Each segment is now recoverable from the committed complete certificate.
        for path in partial.glob("r*.json.gz"):
            path.unlink()
        partial.rmdir()
        print("generated", label, completed[label], flush=True)
    receipt = {
        "cutoff": 149, "width": WIDTH, "range": [args.start, args.stop],
        "scipy": scipy_version, "generated": completed, "interrupted": unfinished,
        "scope": "Each complete tree needs an independent integer verifier. Kernel status remains pending.",
    }
    (args.destination / "generated.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
