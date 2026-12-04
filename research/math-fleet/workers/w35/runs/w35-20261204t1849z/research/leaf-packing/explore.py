"""Explore distinct five-bearing leaves inside worker w35's exact H1.

Discovery only: this does not claim an ancestor or root problem, nor certify
Lean. The old q7841 engine and all launched proof bytes remain unchanged.
"""
from __future__ import annotations

import argparse
import contextlib
import gzip
import hashlib
import importlib.util
import json
import sys
from fractions import Fraction as F
from math import prod
from collections import Counter
from pathlib import Path
from sympy import isprime, nextprime

HERE = Path(__file__).parent
BASE = HERE.parent
spec = importlib.util.spec_from_file_location("old_discovery", BASE / "bounds-7841/discover.py")
d = importlib.util.module_from_spec(spec)
spec.loader.exec_module(d)


def B(p):
    return F(p+1, p-1)


def leaves(cost, thr, I, count):
    out = []
    for a in range(1, 100):
        q = 2**a * 5**cost - 1
        if q >= thr and q not in I and isprime(q):
            out.append(q)
            if len(out) >= count:
                return out
    raise ValueError((cost, thr, I, count))


def packing(I, thr, budget):
    """Largest possible B-product for a set of five-leaves, total cost≤2.

Each q has q+1=2^a*5^b. A cost-two leaf consumes the entire budget; if
there are two leaves, both have cost one and are distinct. Thus only the
first two admissible cost-one primes and first cost-two prime matter.
"""
    assert 0 <= budget <= 2
    if budget == 0:
        return F(1), {"budget": 0, "case": "empty"}
    p = leaves(1, thr, I, budget)
    if budget == 1:
        return B(p[0]), {"budget": 1, "cost1": p, "case": "one_cost1"}
    r = leaves(2, thr, I, 1)[0]
    pair, singleton = B(p[0])*B(p[1]), B(r)
    return max(pair, singleton), {
        "budget": 2, "cost1": p, "cost2": r,
        "pair_bound": str(pair), "singleton_bound": str(singleton),
        "case": "two_cost1" if pair >= singleton else "one_cost2",
    }


old_bounds = d.bounds
old_closure = d.closure
EXTENDED_MERSENNE = False


def closure(I, thr, p):
    if p == 5:
        return None, {"kind": "excluded_five", "p": 5}
    return old_closure(I, thr, p)


def bounds(I, thr, m_lower=13, weighted_lower=False, n_five_budget=False, search_k=1000):
    assert n_five_budget
    lower, upper, data = old_bounds(I, thr, m_lower, weighted_lower, n_five_budget, search_k)
    budget = 3-data["c5"]
    old_five = B(data["zm"])**budget
    new_five, certificate = packing(I, thr, budget)
    upper *= new_five / old_five
    data.update(upper=str(upper), upper_float=float(upper),
                old_five_bound=str(old_five), five_packing=str(new_five),
                packing_certificate=certificate)
    if EXTENDED_MERSENNE:
        old_mersenne = prod(B(q) for q in data["Ms"]) * F(2048, 2047)
        small = [q for q in (3, 7, 31, 127, 8191, 131071, 524287) if q >= thr and q not in I]
        tail_start = max(2147483647, thr)
        new_mersenne = prod(B(q) for q in small) * F(tail_start+1, tail_start-3)
        upper *= new_mersenne / old_mersenne
        data.update(upper=str(upper), upper_float=float(upper),
                    Ms=small, mersenne_tail_start=tail_start,
                    old_mersenne_bound=str(old_mersenne), mersenne_bound=str(new_mersenne))
    return lower, upper, data


def main():
    global EXTENDED_MERSENNE
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-nodes", type=int, default=1000)
    ap.add_argument("--max-threshold", type=int, default=10000)
    ap.add_argument("--search-k", type=int, default=256)
    ap.add_argument("--output", default="tree.json")
    ap.add_argument("--extended-mersenne", action="store_true")
    ap.add_argument("--no-advance", action="store_true", help="Reproduce the original threshold-search order")
    args = ap.parse_args()
    EXTENDED_MERSENNE = args.extended_mersenne
    d.BASE = frozenset((79, 157, 313))
    d.ROOTS = frozenset((313,))
    d.OUT = HERE
    d.closure, d.bounds = closure, bounds
    nodes, stats = [], Counter()

    def visit(I, thr, path):
        index = len(nodes)
        node = {"index": index, "I": sorted(I), "threshold": thr, "path": path}
        nodes.append(node)
        if len(nodes) >= args.max_nodes:
            node["status"] = "unresolved_limit"
        else:
            lo, up, details = bounds(I, thr, 128, True, True, args.search_k)
            if lo >= 2:
                node["status"] = "lower_contradiction"
            elif up < 2:
                node["status"] = "upper_contradiction"
            else:
                p, omitted = int(nextprime(thr-1)), 0
                while p <= args.max_threshold:
                    if p in I or p == 5:
                        p = int(nextprime(p))
                        continue
                    J, reason = closure(I, thr, p)
                    if J is not None:
                        break
                    omitted += 1
                    p = int(nextprime(p))
                advanced = min(p, args.max_threshold+1)
                node["omitted_prime_count"] = omitted
                if advanced > thr and not args.no_advance:
                    # All intervening primes were known or individually impossible.
                    # Re-use that stronger threshold before adding another branch.
                    lo, up, details = bounds(I, advanced, 128, True, True, args.search_k)
                    node["advanced_threshold"] = advanced
                if up < 2:
                    node["status"] = "upper_after_exclusions"
                elif p > args.max_threshold:
                    node["status"] = "unresolved_threshold"
                else:
                    node["status"] = "branch"
                    node["branch_prime"] = p
                    J, reason = closure(I, advanced, p)
                    assert J is not None, ("threshold changed candidate", index, p, reason)
                    node["exclude_child"] = visit(I, p+1, path+[-p])
                    node["include_child"] = visit(J, p+1, path+[p])
            # Negative exploration keeps only compact numerical data, not the
            # large lists of every excluded parent or omitted prime.
            node.update({k: details[k] for k in ("lower", "upper", "upper_float", "c5",
                        "packing_certificate", "five_packing", "Ms")})
            node["unknown_parent_bounds"] = {p: w["minimum"] for p, w in details["beta_proof"].items()
                                             if w["kind"] == "unknown_parent_lower_bound"}
        stats[node["status"]] += 1
        return index

    visit(d.BASE, 3, [])
    data = {"discovery_only": True, "lean_checked": False, "settings": vars(args),
            "scope": "Exploration only inside exact claimed w35 H1; no ancestor/root claim",
            "initial_known_primes": sorted(d.BASE), "initial_roots": sorted(d.ROOTS),
            "strengthening": "Distinct five-leaf packing, threshold advancement, optional extended Mersenne tail",
            "extended_mersenne": EXTENDED_MERSENNE, "stats": dict(stats), "nodes": nodes}
    path = HERE / args.output
    summary = {k: v for k, v in data.items() if k != "nodes"}
    unresolved = [n for n in data["nodes"] if n["status"].startswith("unresolved")]
    summary["node_count"] = len(data["nodes"])
    summary["script_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    summary["first_unresolved"] = [{"index": n["index"], "path": n["path"], "I": n["I"],
        "threshold": n.get("advanced_threshold", n["threshold"]), "lower": n.get("lower"),
        "upper": n.get("upper"), "unknown_parent_bounds": n.get("unknown_parent_bounds")}
        for n in unresolved[:10]]
    (HERE / (args.output + ".summary.json")).write_text(json.dumps(summary, indent=2)+"\n")
    if not unresolved:
        with gzip.open(str(path)+".gz", "wt", compresslevel=9) as target:
            json.dump(data, target, indent=2)
    print(json.dumps({"stats": data["stats"], "nodes": len(data["nodes"]),
                      "closed": not unresolved, "summary": str(path)+".summary.json"}))


if __name__ == "__main__":
    main()
