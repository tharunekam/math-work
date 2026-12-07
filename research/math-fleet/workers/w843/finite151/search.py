"""Search the 36th primorial for a 450-site obstruction and replay every answer exactly."""
import argparse
import hashlib
import json
import os
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path


def primes_to(limit):
    primes = []
    for n in range(2, limit + 1):
        if all(n % p for p in primes):
            primes.append(n)
    return primes


PRIMES = primes_to(151)
WIDTH = 450


def price(sites, primes):
    """A floating-point LP proposes nonnegative integral weights. Only exact prices count."""
    if not sites:
        return None
    groups = []
    for p in primes:
        bins = [[] for _ in range(p)]
        for i, n in enumerate(sites):
            bins[n % p].append(i)
        groups.append([row for row in bins if row])

    def valid(weights):
        total = sum(weights)
        price = sum(max(sum(weights[i] for i in row) for row in bins) for bins in groups)
        if total > price:
            return {"type": "weights", "sites": [[n, w] for n, w in zip(sites, weights) if w]}
        return None

    unit = valid([1] * len(sites))
    if unit:
        return unit

    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix

    n, k = len(sites), len(primes)
    offsets, indices, values = [], [], []
    row = 0
    for g, bins in enumerate(groups):
        for cols in bins:
            offsets.extend([row] * (len(cols) + 1))
            indices.extend(cols)
            indices.append(n + g)
            values.extend([1] * len(cols))
            values.append(-1)
            row += 1
    matrix = coo_matrix((values, (offsets, indices)), shape=(row, n + k)).tocsr()
    mass = np.r_[np.ones(n), np.zeros(k)]
    result = linprog(np.r_[np.zeros(n), np.ones(k)], A_ub=matrix, b_ub=np.zeros(row),
                     A_eq=mass.reshape(1, -1), b_eq=[1], bounds=(0, None), method="highs")
    if not result.success:
        # Subdivide the residue disjunction if the LP cannot propose a certificate.
        return None
    if result.fun >= 1 - 1e-10:
        return None
    for scale in (64, 256, 1024, 16384, 262144, 4194304, 67108864):
        weights = [max(0, round(float(v) * n * scale)) for v in result.x[:n]]
        witness = valid(weights)
        if witness:
            return witness
    return None


def search(label):
    import sys
    sys.setrecursionlimit(1200)
    fixed = [0, *map(int, label.split("-"))]
    sites = [n for n in range(1, WIDTH + 1) if all(n % p != r for p, r in zip(PRIMES, fixed))]

    def visit(live, depth):
        if not live:
            raise RuntimeError(f"all sites covered on search below {label}")
        proof = price(live, PRIMES[depth:])
        if proof:
            return proof
        if depth == len(PRIMES):
            raise AssertionError("the unit weights already separate a nonempty residual set")
        p = PRIMES[depth]
        return {"prime": p, "children": [visit([n for n in live if n % p != r], depth + 1)
                                          for r in range(p)]}

    return {"cutoff": 151, "length": WIDTH, "profile": fixed, "tree": visit(sites, len(fixed))}


def check_certificate(data, ident):
    """Independent exact arithmetic. Do not import the solver, NumPy, or numerical tolerances."""
    pset = [p for p in range(2, 152) if all(p % q for q in range(2, p))]
    fixed = data["profile"]
    if data["cutoff"] != 151 or data["length"] != 450 or fixed != [0, *map(int, ident.split("-"))]:
        raise ValueError("wrong statement")
    if len(fixed) != 5 or not all(type(r) is int and 0 <= r < p for p, r in zip(pset, fixed)):
        raise ValueError("invalid fixed residues")
    stats = {"splits": 0, "leaves": 0, "arms": 0, "weighted_sites": 0, "least_margin": None}

    def replay(node, residues):
        depth = len(residues)
        if "children" in node:
            p = pset[depth]
            if node["prime"] != p or len(node["children"]) != p:
                raise ValueError("incomplete residue split")
            stats["splits"] += 1
            stats["arms"] += p
            for r, child in enumerate(node["children"]):
                replay(child, [*residues, r])
            return
        if node["type"] != "weights" or not node["sites"]:
            raise ValueError("empty obstruction")
        weight = {}
        for t, w in node["sites"]:
            if type(t) is not int or type(w) is not int or not 1 <= t <= 450 or w <= 0 or t in weight:
                raise ValueError("invalid site/weight")
            if any(t % p == r for p, r in zip(pset, residues)):
                raise ValueError("weight on a fixed residue")
            weight[t] = w
        bound = 0
        for p in pset[depth:]:
            sums = [0] * p
            for t, w in weight.items():
                sums[t % p] += w
            bound += max(sums)
        difference = sum(weight.values()) - bound
        if difference <= 0:
            raise ValueError("nonpositive separation margin")
        stats["leaves"] += 1
        stats["weighted_sites"] += len(weight)
        last = stats["least_margin"]
        stats["least_margin"] = difference if last is None else min(difference, last)

    replay(data["tree"], fixed)
    if stats["leaves"] != 1 + stats["arms"] - stats["splits"]:
        raise ValueError("incomplete disjunction tree")
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--shard", type=int, default=0)
    parser.add_argument("--shards", type=int, default=1)
    parser.add_argument("--parallel", type=int, default=1)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards or args.parallel < 1:
        raise ValueError("invalid worker selection")
    plan = json.loads(args.plan.read_bytes())
    assert plan["cutoff"] == 151 and plan["width"] == 450 and plan["fixed_primes"] == [2,3,5,7,11]
    reps = plan["representatives"]
    if len(reps) != 189 or len(set(reps)) != 189:
        raise ValueError("incomplete normalized census")
    selected = reps[args.shard::args.shards]
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    manifest = {}
    def output(label, raw):
        data = json.loads(raw)
        stats = check_certificate(data, label)
        manifest[label] = {"file": label + ".json", "sha256": hashlib.sha256(raw).hexdigest(), **stats}
        print(label, stats, flush=True)
    for label in selected:
        file = out / (label + ".json")
        if file.is_file():
            output(label, file.read_bytes())
    missing = [label for label in selected if label not in manifest]
    if args.check_only and missing:
        raise ValueError("missing certificate files")
    if missing:
        with ProcessPoolExecutor(max_workers=args.parallel) as pool:
            futures = {pool.submit(search, label): label for label in missing}
            for ready in as_completed(futures):
                label = futures[ready]
                raw = (json.dumps(ready.result(), separators=(",", ":")) + "\n").encode()
                output(label, raw)
                path = out / (label + ".json")
                temporary = path.with_suffix(".tmp")
                temporary.write_bytes(raw)
                os.replace(temporary, path)
    if set(manifest) != set(selected):
        raise ValueError("unresolved classes remain")
    (out / "manifest.json").write_text(json.dumps(manifest, sort_keys=True, indent=2) + "\n")
    print(f"Independently replayed {len(selected)} complete classes.", flush=True)


if __name__ == "__main__":
    main()
