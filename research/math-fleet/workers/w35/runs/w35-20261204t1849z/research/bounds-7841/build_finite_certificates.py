"""Reduce the closed q7841 tree to finite arithmetic certificates.

G0 records necessary conditions for a prime in P; iterated G predicates record
those same conditions for finitely many generations of selected factors.
No recursive factorization function is trusted by the eventual Lean proof:
the witness set C is an explicit finite set, all of whose entries are proved
prime, and all finite assertions are submitted to Lean's kernel decision.
"""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from functools import lru_cache
from sympy import isprime, primerange

HERE = Path(__file__).parent
spec = importlib.util.spec_from_file_location("discovery", HERE / "discover.py")
d = importlib.util.module_from_spec(spec)
spec.loader.exec_module(d)


def obstruction(I, thr, p):
    """Find selected prime witnesses for the discovery closure obstruction."""
    J = {q: [] for q in I}
    pending = [(p, [p])]
    pred = {c: q for q in I for c in d.odd_children(q)}
    c5 = sum(d.factors(q).get(5, 0) for q in I)
    while pending:
        q, path = pending.pop()
        if q in J:
            continue
        if q < thr:
            return set(path[1:])
        J[q] = path
        c5 += d.factors(q).get(5, 0)
        if c5 > 3:
            return set().union(*(set(v[1:]) for v in J.values()))
        for c, e in d.factors(q).items():
            if c in (2, 5):
                continue
            if e > 1 or c in d.ROOTS:
                return set(path[1:]) | {c}
            if c in pred and pred[c] != q:
                return set(path[1:]) | set(J[pred[c]][1:]) | {c}
            pred[c] = q
            pending.append((c, path + [c]))
    raise AssertionError(("no obstruction", I, thr, p))


def main():
    tree = json.loads((HERE / "tree-budget-k256.json").read_text())
    out = {"discovery_only": True, "lean_checked": False, "source_tree": "tree-budget-k256.json", "nodes": []}
    for n in tree["nodes"]:
        I, thr = frozenset(n["I"]), n["threshold"]
        C = set()
        D = sorted((c, q) for q in I for c in d.odd_children(q))
        C.update(c for c, _ in D)
        if n["status"] == "branch":
            for p in primerange(thr, n["branch_prime"]):
                if p not in I and p != 5:
                    C.update(obstruction(I, thr, int(p)))
        if n["status"] == "upper_contradiction":
            for cstr, w in n["beta_proof"].items():
                if w["kind"] != "unknown_parent_lower_bound":
                    continue
                c, t = int(cstr), w["minimum"]
                for k in range(1, t//c + 1):
                    p = c*k - 1
                    if not isprime(p) or p in I or p < thr or p == 5:
                        continue
                    children = d.odd_children(p)
                    if children and min(children) < c:
                        C.add(min(children))
                        continue
                    C.update(obstruction(I, thr, p))
        C = sorted(C)
        assert all(isprime(c) and c not in (2, 5) for c in C)
        c5 = sum(d.factors(q).get(5, 0) for q in I)

        def G0(p):
            return (p >= 2 and isprime(p) and p not in (2, 5)
                and (p >= thr or p in I)
                and all((p+1) % (c*c) != 0 for c in C)
                and all((p+1) % c != 0 or p == q for c, q in D)
                and (p in I or (p+1) % (5**(4-c5)) != 0)
                and (p+1) % 313 != 0 and (p+1) % 470461 != 0)

        @lru_cache(None)
        def G(depth, p):
            return G0(p) and (depth == 0 or
                all((p+1) % c != 0 or G(depth-1, c) for c in C))

        cases = []
        if n["status"] == "branch":
            for p in range(n["branch_prime"]):
                if p not in I:
                    cases.append((p, True))
        if n["status"] == "upper_contradiction":
            for cstr, w in n["beta_proof"].items():
                if w["kind"] != "unknown_parent_lower_bound":
                    continue
                c, t = int(cstr), w["minimum"]
                for k in range(t//c + 1):
                    p = max(0, c*k - 1)
                    hmin = all((p+1) % z != 0 or c <= z for z in C)
                    if t > p:
                        cases.append((p, hmin))
        depth = next((depth for depth in range(10)
                      if all(not relevant or not G(depth, p) for p, relevant in cases)), None)
        assert depth is not None, ("insufficient depth", n["index"],
            [p for p, relevant in cases if relevant and G(9, p)])
        out["nodes"].append({"index": n["index"], "C": C, "D": D,
                             "c5": c5, "depth": depth,
                             "checked_arithmetic_cases": len(cases)})
    (HERE / "finite-certificates.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps({"nodes": len(out["nodes"]),
                      "max_C": max(len(n["C"]) for n in out["nodes"]),
                      "cases": sum(n["checked_arithmetic_cases"] for n in out["nodes"])}))


if __name__ == "__main__":
    main()
