"""Independent integer audit of a recorded finite search.

This is research evidence, not a Lean theorem or an official target verdict.
The audit uses only supplied proper-divisor witnesses to discard candidates.
It does not call a primality oracle.  Fixed-point DP values are upper bounds.
"""

from __future__ import annotations

import argparse
import base64
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import gzip
import hashlib
from itertools import product
import json
from math import prod
from pathlib import Path
import time


def read_packet(path: Path):
    data = path.read_bytes()
    if path.name.endswith(".gz.base64"):
        data = gzip.decompress(base64.b64decode(data))
    return json.loads(data), hashlib.sha256(data).hexdigest()


def ceildiv(a: int, b: int) -> int:
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def canonical(fs):
    return tuple(sorted((int(p), int(e)) for p, e in fs.items() if e))


def divisor_vectors(fs):
    keys = tuple(p for p, _ in fs)
    exps = tuple(e for _, e in fs)
    return exps, [
        (prod(p ** e for p, e in zip(keys, es)), es)
        for es in product(*(range(e + 1) for e in exps))
    ]


def audit(search_path: Path, witness_path: Path, mode: str, scale_bits: int):
    start = time.monotonic()
    search, search_sha = read_packet(search_path)
    witnesses, witness_sha = read_packet(witness_path)
    assert not search["open"], "The recorded search has open subtrees"
    assert not witnesses["unresolved"], "A composite witness is missing"
    factor = {}
    for n, q in witnesses["witnesses"]:
        assert 1 < q < n and n % q == 0, (n, q)
        assert n not in factor or factor[n] == q
        factor[n] = q
    assert len(factor) == witnesses["total"] == witnesses["proved"]
    assert set(search["composites"]) <= factor.keys()

    if mode == "no383":
        initial_fs = canonical({3: 4, 31: 1, 47: 1, 127: 1})
        initial_N = 414
        upper = F(134893431, 2**27)
    else:
        assert mode == "with281"
        initial_fs = canonical({3: 3, 31: 1, 127: 1, 281: 1})
        initial_N = 681
        upper = F(268830171, 2**28)
    big = 2**200
    lower = upper * F(big, big + 1)
    seed = F(big + 1, big - 1)
    scale = 2**scale_bits
    scan_bound = 2**50
    stats = Counter()
    observed_skips = set()

    def composite(n):
        if n in factor:
            observed_skips.add(n)
            stats["composite_lookup_hits"] += 1
            return True
        return False

    @lru_cache(None)
    def first_floor(d, N):
        a = max(1, (N // d).bit_length())
        while d * 2**a - 1 < N:
            a += 1
        # Earlier exponents are strictly below N.  Missing witnesses cause
        # a conservative early stop; they never cause a candidate to vanish.
        assert a == 1 or d * 2**(a - 1) - 1 < N
        while (r := d * 2**a - 1) < scan_bound and composite(r):
            a += 1
        return r

    @lru_cache(None)
    def charge(r):
        k = 2
        for _ in range(40):
            g = k * r - 1
            if g >= scan_bound or not composite(g):
                break
            k += 2
        else:
            g = k * r - 1
        assert r > 1 and g >= 2 * r - 1
        return F((r + 1) * (g + 1), r * (g - 1))

    finite_mersenne_exponents = (2, 3, 5, 7, 13, 17, 19, 31)
    for a in range(2, 61):
        if a not in finite_mersenne_exponents:
            assert composite(2**a - 1)

    @lru_cache(None)
    def pure_cap(N):
        value = prod(
            (charge(2**a - 1) for a in finite_mersenne_exponents
             if 2**a - 1 >= N),
            start=F(1),
        )
        k = max(61, (N + 1).bit_length() - 1)
        while 2**k - 1 < N:
            k += 1
        assert k >= 61 and 2**k - 1 >= N
        assert k == 61 or 2**(k - 1) - 1 < N
        tail = 2**(k - 2)
        return value * F(tail, tail - 1)

    def rounded_cap(fs, N):
        exps, ds = divisor_vectors(fs)
        options = []
        for d, es in ds:
            if d == 1:
                continue
            w = charge(first_floor(d, N))
            C = ceildiv(scale * w.numerator, w.denominator)
            assert F(C, scale) >= w >= 1
            options.append((es, C))

        @lru_cache(None)
        def best(state):
            B = scale
            for es, C in options:
                if all(e <= b for e, b in zip(es, state)):
                    prev = best(tuple(b - e for e, b in zip(es, state)))
                    B = max(B, ceildiv(C * prev, scale))
                    stats["potential_edges"] += 1
            assert B >= scale
            stats["potential_states"] += 1
            stats["max_potential_bits"] = max(stats["max_potential_bits"], B.bit_length())
            return B

        B = best(exps)
        # Match CertificateBounds.lean: round each finite multiplication up,
        # then include every exponent at least 61 in the universal tail.
        Cp = scale
        for a in finite_mersenne_exponents:
            r = 2**a - 1
            if r >= N:
                w = charge(r)
                Cw = ceildiv(scale * w.numerator, w.denominator)
                Cp = ceildiv(Cp * Cw, scale)
        tail = 2**59
        Ct = ceildiv(scale * tail, tail - 1)
        Cp = ceildiv(Cp * Ct, scale)
        assert F(Cp, scale) >= pure_cap(N)
        cap = ceildiv(B * Cp, scale)
        return F(cap, scale)

    records = search["records"]
    by_path = {tuple(rec["path"]): rec for rec in records}
    assert len(by_path) == len(records), "Duplicate node paths"
    visited = set()
    min_margin = None
    largest_rounding_increase = F(0)
    worst_path = None
    largest_A_bits = 0

    def walk(path, fs, A, N):
        nonlocal largest_rounding_increase, worst_path, largest_A_bits, min_margin
        assert path not in visited
        visited.add(path)
        rec = by_path[path]
        assert tuple(tuple(x) for x in rec["budget"]) == fs
        assert F(rec["A"]) == A and rec["N"] == N
        assert all(q < N and e > 0 for q, e in fs)
        largest_A_bits = max(largest_A_bits, A.numerator.bit_length(), A.denominator.bit_length())
        need = lower / (A * seed)
        assert need > 1
        kind = rec["kind"]
        stats[kind] += 1
        if kind == "pruned":
            assert F(rec["need"]) == need
            cap = rounded_cap(fs, N)
            assert cap >= F(rec["cap"]), "Rounded cap undershoots recorded exact cap"
            assert cap < need, ("Rounded cap fails", path)
            margin = need - cap
            if min_margin is None or margin < min_margin:
                min_margin = margin
                worst_path = path
            largest_rounding_increase = max(largest_rounding_increase, cap - F(rec["cap"]))
            return

        assert kind in ("branch", "no_candidates")
        M = sum(e for _, e in fs)
        exact_cutoff = F(2 * M + 4) / (need - 1) + 2 * M + 3
        U = exact_cutoff.numerator // exact_cutoff.denominator + 1
        assert rec["U"] == U and U < 2**199
        children = rec["candidates"]
        assert children == sorted(set(children))
        if kind == "no_candidates":
            assert not children
        candidates = {}
        _, ds = divisor_vectors(fs)
        for d, es in ds:
            a = max(1, (N // d).bit_length())
            while d * 2**a - 1 < N:
                a += 1
            assert a == 1 or d * 2**(a - 1) - 1 < N
            while (r := d * 2**a - 1) <= U:
                stats["enumerated_values"] += 1
                if A * F(r + 1, r) < upper:
                    if r in children:
                        assert r not in candidates
                        candidates[r] = (d, es)
                    else:
                        assert composite(r), ("Uncovered candidate", path, r)
                a += 1
        assert set(candidates) == set(children)
        for r in children:
            d, es = candidates[r]
            assert r >= N and all(q != r for q, _ in fs)
            fs2 = {q: e - x for (q, e), x in zip(fs, es)}
            fs2[r] = 1
            walk(path + (r,), canonical(fs2), A * F(r + 1, r), r + 1)

    walk((), initial_fs, F(1), initial_N)
    assert visited == set(by_path), "Orphan records"
    assert min_margin is not None
    return {
        "status": "INTEGER_AUDIT_ONLY_NOT_LEAN_CHECKED",
        "search_file": str(search_path),
        "search_decompressed_sha256": search_sha,
        "witness_file": str(witness_path),
        "witness_decompressed_sha256": witness_sha,
        "mode": mode,
        "scale_bits": scale_bits,
        "pure_rounding": "per-charge and per-multiplication upward; fixed all-exponent tail from 61",
        "seconds": time.monotonic() - start,
        "nodes": len(visited),
        "proper_divisor_witnesses_checked": len(factor),
        "distinct_witnesses_used": len(observed_skips),
        "all_node_states_reconstructed": True,
        "all_branch_candidates_covered": True,
        "all_recorded_prunes_survive_upward_rounding": True,
        "minimum_rounded_margin": str(min_margin),
        "minimum_rounded_margin_float": float(min_margin),
        "maximum_rounding_increase": str(largest_rounding_increase),
        "maximum_rounding_increase_float": float(largest_rounding_increase),
        "worst_rounded_margin_path": worst_path,
        "largest_exact_prefix_integer_bits": largest_A_bits,
        "first_floor_cache": first_floor.cache_info()._asdict(),
        "charge_cache": charge.cache_info()._asdict(),
        "stats": dict(stats),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("search", type=Path)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--mode", choices=("no383", "with281"), required=True)
    parser.add_argument("--scale-bits", type=int, default=80)
    args = parser.parse_args()
    result = audit(args.search, args.witnesses, args.mode, args.scale_bits)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
