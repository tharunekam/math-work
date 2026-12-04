"""Exact rational discovery for q=7841; not a Lean verification receipt.

Uses the S1/S3/S4/S6/S8 consequences, the five-adic budget, and the
unchanged master5 upper bound. Every numerical inequality is rational.
"""
from __future__ import annotations

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from pathlib import Path
from sympy import factorint, isprime, nextprime

BASE = frozenset((3, 23, 79, 157, 313, 919, 7351, 235231, 470461))
ROOTS = frozenset((313, 470461))
OUT = Path(__file__).parent


@lru_cache(None)
def factors(p: int) -> dict[int, int]:
    return {int(q): int(e) for q, e in factorint(p + 1).items()}


def odd_children(p: int) -> tuple[int, ...]:
    return tuple(sorted(q for q in factors(p) if q not in (2, 5)))


def closure(I: frozenset[int], thr: int, p: int):
    """Assume p in P; return its forced closure or a concrete obstruction."""
    J = set(I)
    pending = [p]
    predecessors = {}
    for q in I:
        for c in odd_children(q):
            predecessors[c] = q
    c5 = sum(factors(q).get(5, 0) for q in I)
    while pending:
        q = pending.pop()
        if q in J:
            continue
        if q < thr:
            return None, {"kind": "excluded_small", "p": q, "threshold": thr}
        J.add(q)
        c5 += factors(q).get(5, 0)
        if c5 > 3:  # 5 already divides 2^m+1.
            return None, {"kind": "five_budget", "successor_valuation": c5,
                          "forced": sorted(J)}
        for c, e in factors(q).items():
            if c in (2, 5):
                continue
            if e > 1:
                return None, {"kind": "successor_square", "p": q, "c": c, "e": e}
            if c in ROOTS:
                return None, {"kind": "blocked_root", "p": q, "c": c}
            if c in predecessors and predecessors[c] != q:
                return None, {"kind": "collision", "p": q, "other": predecessors[c], "c": c}
            predecessors[c] = q
            pending.append(c)
    return frozenset(J), None


def beta_weights(I: frozenset[int], thr: int, search_k: int = 1000):
    pred = {c: p for p in I for c in odd_children(p)}
    beta = {}
    proof = {}
    for c in sorted(I, reverse=True):
        a, b = F(c + 1, c), F(c + 1, c - 1)
        if c in ROOTS:
            beta[c] = a
            proof[c] = {"kind": "root"}
        elif c in pred:
            p = pred[c]
            if min(odd_children(p)) != c:
                beta[c] = a
                proof[c] = {"kind": "nonminimum", "parent": p,
                            "smaller_child": min(odd_children(p))}
            else:
                beta[c] = a * beta[p]
                proof[c] = {"kind": "known_parent", "parent": p}
        else:
            start = max(1, (thr + 1 + 2*c - 1) // (2*c))
            rejected = []
            t = None
            for k in range(start, start + search_k):
                p = 2*k*c - 1
                if not isprime(p):
                    continue
                if p in I:
                    raise AssertionError((c, p))
                ch = odd_children(p)
                if ch and min(ch) != c:
                    continue
                J, reason = closure(I, thr, p)
                if J is None:
                    rejected.append({"p": p, "reason": reason})
                    continue
                t = p
                break
            if t is None:
                t = 2*(start + search_k)*c - 1
            beta[c] = min(b, a * F(t + 1, t - 1))
            proof[c] = {"kind": "unknown_parent_lower_bound", "minimum": t,
                        "start_k": start, "rejected": rejected}
        assert a <= beta[c] <= b, (c, a, beta[c], b)
    return beta, proof


def bounds(I: frozenset[int], thr: int, m_lower: int = 13, weighted_lower: bool = False,
           n_five_budget: bool = False, search_k: int = 1000):
    beta, proof = beta_weights(I, thr, search_k)
    IL = tuple(p for p in sorted(I) if not odd_children(p))
    Ms = tuple(p for p in (3, 7, 31, 127) if p >= thr and p not in I)
    c5 = sum(factors(p).get(5, 0) for p in I)
    zm = next((p for p in (19, 79, 199, 499) if p >= thr and p not in I), max(1249, thr))
    # zleaf_cases gives >=1249, and the threshold gives >=thr.
    upper = F(2**m_lower + 1, 2**m_lower) * F(626, 625) * prod(beta[p] for p in IL)
    available_fives = 3 if n_five_budget else 4
    upper *= prod(F(p + 1, p - 1) for p in Ms) * F(2048, 2047) * F(zm + 1, zm - 1)**max(0, available_fives-c5)
    lower = prod(F(p + 1, p) for p in I)
    if weighted_lower:
        lower *= F(626, 625)
    return lower, upper, {
        "lower": str(lower), "upper": str(upper), "upper_float": float(upper),
        "IL": IL, "Ms": Ms, "c5": c5, "zm": zm,
        "beta": {p: str(v) for p, v in beta.items()}, "beta_proof": proof,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-nodes", type=int, default=1000)
    ap.add_argument("--max-threshold", type=int, default=1000)
    ap.add_argument("--m-lower", type=int, default=13)
    ap.add_argument("--weighted-lower", action="store_true")
    ap.add_argument("--n-five-budget", action="store_true")
    ap.add_argument("--search-k", type=int, default=1000)
    ap.add_argument("--output", default="tree.json")
    args = ap.parse_args()
    nodes = []
    stats = Counter()

    def visit(I, thr, path):
        idx = len(nodes)
        rec = {"index": idx, "I": sorted(I), "threshold": thr, "path": path}
        nodes.append(rec)
        if len(nodes) >= args.max_nodes or thr > args.max_threshold:
            rec["status"] = "unresolved_limit"
            stats[rec["status"]] += 1
            return idx
        lower, upper, data = bounds(I, thr, args.m_lower, args.weighted_lower,
                                    args.n_five_budget, args.search_k)
        rec.update(data)
        if lower >= 2:
            rec["status"] = "lower_contradiction"
        elif upper < 2:
            rec["status"] = "upper_contradiction"
        else:
            p = int(nextprime(thr - 1))
            omitted = []
            while True:
                if p in I or p == 5:
                    p = int(nextprime(p))
                    continue
                J, reason = closure(I, thr, p)
                if J is not None:
                    break
                omitted.append({"p": p, "reason": reason})
                p = int(nextprime(p))
                if p > args.max_threshold:
                    break
            rec["omitted"] = omitted
            rec["branch_prime"] = p
            if p > args.max_threshold:
                rec["status"] = "unresolved_threshold"
            else:
                rec["status"] = "branch"
                # Exclude first, since the resulting upper bound is often decisive.
                rec["exclude_child"] = visit(I, p+1, path + [-p])
                rec["include_child"] = visit(J, p+1, path + [p])
        stats[rec["status"]] += 1
        return idx

    visit(BASE, 3, [])
    out = {"discovery_only": True, "lean_checked": False, "q": 7841,
           "settings": vars(args),
           "stats": dict(stats), "nodes": nodes}
    (OUT / args.output).write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out["stats"], sort_keys=True), flush=True)
    for n in nodes:
        if n["status"].startswith("unresolved"):
            print("UNRESOLVED", n["index"], n["path"], n.get("upper_float"), flush=True)


if __name__ == "__main__":
    main()
