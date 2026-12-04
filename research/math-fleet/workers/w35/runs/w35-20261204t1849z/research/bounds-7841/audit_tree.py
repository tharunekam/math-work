"""Independent finite-data audit of tree-budget.json, not a Lean checker.

This file does not import discover.py or SymPy.  It saturates entire successor
sets before checking obstructions, uses trial division, and re-enumerates all
prime candidates below every asserted threshold and parent bound.
"""
from __future__ import annotations

import hashlib
import json
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent
TREE = HERE / "tree-budget.json"
ROOTS = {313, 470461}
BASE = {3, 23, 79, 157, 313, 919, 7351, 235231, 470461}
COUNTS = Counter()


def ensure(condition, detail):
    if not condition:
        raise AssertionError(detail)


@lru_cache(None)
def factor(n):
    """Complete factorization by elementary trial division."""
    original = n
    out = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            exponent = 0
            while n % d == 0:
                n //= d
                exponent += 1
            out[d] = exponent
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = 1
    ensure(prod(p**e for p, e in out.items()) == original, ("factorization", original))
    return out


@lru_cache(None)
def prime(n):
    return n >= 2 and factor(n) == {n: 1}


def children(p):
    return set(factor(p + 1)) - {2, 5}


def valuation5(p):
    return factor(p + 1).get(5, 0)


def saturation(I, p):
    S = set(I) | {p}
    old = set()
    while old != S:
        old = set(S)
        S.update(c for q in old for c in children(q))
    ensure(all(prime(q) and q not in (2, 5) for q in S), ("nonprime saturation", S))
    return S


def violations(I, threshold, S):
    out = []
    for q in sorted(S):
        if q < threshold and q not in I:
            out.append(("excluded_small", q))
        for c in sorted(children(q)):
            if factor(q + 1)[c] >= 2:
                out.append(("successor_square", q, c))
            if c in ROOTS:
                out.append(("blocked_root", q, c))
    for p, q in combinations(sorted(S), 2):
        out.extend(("collision", p, q, c) for c in children(p) & children(q))
    if sum(valuation5(q) for q in S) >= 4:
        out.append(("five_budget", sum(valuation5(q) for q in S)))
    return out


def validate_recorded_reason(I, threshold, p, reason):
    S = saturation(I, p)
    ensure(violations(I, threshold, S), ("unobstructed rejected candidate", p))
    kind = reason["kind"]
    if kind == "excluded_small":
        q = reason["p"]
        ok = q in S and q not in I and q < threshold and reason["threshold"] == threshold
    elif kind == "successor_square":
        q, c = reason["p"], reason["c"]
        ok = q in S and c in children(q) and factor(q + 1)[c] == reason["e"] >= 2
    elif kind == "blocked_root":
        q, c = reason["p"], reason["c"]
        ok = q in S and c in ROOTS and c in children(q)
    elif kind == "collision":
        q, r, c = reason["p"], reason["other"], reason["c"]
        ok = q != r and q in S and r in S and c in children(q) & children(r)
    elif kind == "five_budget":
        forced = set(reason["forced"])
        val = sum(valuation5(q) for q in forced)
        ok = forced <= S and val == reason["successor_valuation"] and val >= 4
    else:
        raise AssertionError(("unknown obstruction", reason))
    ensure(ok, ("invalid recorded obstruction", p, reason))
    COUNTS["reasons_" + kind] += 1


def A(p):
    return Fraction(p + 1, p)


def B(p):
    return Fraction(p + 1, p - 1)


def verify_beta(node):
    I, threshold = set(node["I"]), node["threshold"]
    recorded = {int(p): Fraction(v) for p, v in node["beta"].items()}
    ensure(set(recorded) == I, ("beta domain", node["index"]))
    expected = {}
    for c in sorted(I, reverse=True):
        proof = node["beta_proof"][str(c)]
        parents = {p for p in I if c in children(p)}
        ensure(len(parents) <= 1, ("multiple known parents", c))
        if c in ROOTS:
            ensure(not parents and proof == {"kind": "root"}, ("root beta", c))
            value = A(c)
        elif parents:
            p = next(iter(parents))
            ensure(p > c, ("nondecreasing successor", p, c))
            if min(children(p)) != c:
                ensure(proof == {"kind": "nonminimum", "parent": p,
                                 "smaller_child": min(children(p))}, ("nonminimum beta", c))
                value = A(c)
            else:
                ensure(proof == {"kind": "known_parent", "parent": p}, ("known beta", c))
                value = A(c) * expected[p]
        else:
            ensure(proof["kind"] == "unknown_parent_lower_bound", ("unknown beta", c))
            t = proof["minimum"]
            ensure(t >= threshold and t >= 2 and (t + 1) % (2 * c) == 0, ("parent bound", c, t))
            ensure(proof["start_k"] == max(1, (threshold + 2 * c) // (2 * c)), ("start k", c))
            recorded_rejections = {r["p"]: r["reason"] for r in proof["rejected"]}
            ensure(len(recorded_rejections) == len(proof["rejected"]), ("duplicate rejection", c))
            actual_rejections = set()
            # Enumerate from k=1, independently of discover.py's search window.
            for k in range(1, (t + 1) // (2 * c)):
                p = 2 * k * c - 1
                COUNTS["parent_integer_candidates"] += 1
                if not prime(p) or p in (2, 5) or min(children(p)) != c:
                    continue
                ensure(p not in I, ("missed known parent", c, p))
                if p < threshold:
                    COUNTS["parent_candidates_excluded_by_threshold"] += 1
                    continue
                ensure(violations(I, threshold, saturation(I, p)),
                       ("parent bound misses admissible prime", node["index"], c, p, t))
                actual_rejections.add(p)
                COUNTS["parent_prime_obstructions"] += 1
            ensure(actual_rejections == set(recorded_rejections),
                   ("parent rejection interval mismatch", node["index"], c))
            for p, reason in recorded_rejections.items():
                validate_recorded_reason(I, threshold, p, reason)
            value = min(B(c), A(c) * B(t))
            COUNTS["unknown_parent_bounds"] += 1
        ensure(A(c) <= value <= B(c), ("hB bounds", node["index"], c, value))
        ensure(recorded[c] == value, ("beta value", node["index"], c))
        expected[c] = value
    return expected


def main():
    tree = json.loads(TREE.read_text())
    ensure(tree["q"] == 7841 and tree["discovery_only"] and not tree["lean_checked"], "scope")
    ensure(tree["settings"]["m_lower"] == 32 and tree["settings"]["weighted_lower"]
           and tree["settings"]["n_five_budget"], "settings")
    nodes = tree["nodes"]
    ensure([n["index"] for n in nodes] == list(range(len(nodes))), "indices")
    ensure(set(nodes[0]["I"]) == BASE and nodes[0]["threshold"] == 3 and nodes[0]["path"] == [], "root")
    ensure(all(prime(p) for p in BASE), "base primes")
    ensure(pow(2, 15682, 470461) == 470460, "initial divisor")
    ensure(pow(2, 15682, 5) == 4, "seed 5 divisor")
    ensure(626 == 2 * 313, "kernel root")
    ensure(saturation({313}, 470461) == BASE, "forced base completeness")
    ensure(not violations(BASE, 3, BASE), "base contradictions")
    reached = set()
    frontier = [0]
    upper_gaps, lower_gaps = [], []
    while frontier:
        index = frontier.pop()
        ensure(index not in reached and 0 <= index < len(nodes), ("cycle/shared child", index))
        reached.add(index)
        n = nodes[index]
        I, threshold = set(n["I"]), n["threshold"]
        ensure(len(I) == len(n["I"]) and BASE <= I and threshold >= 3, ("node set", index))
        ensure(saturation(I, 3) == I and not violations(I, threshold, I), ("node consistency", index))
        beta = verify_beta(n)
        IL = {p for p in I if not children(p)}
        Ms = {p for p in (3, 7, 31, 127) if p >= threshold and p not in I}
        c5 = sum(valuation5(p) for p in I)
        known_small_z = [p for p in (19, 79, 199, 499) if p >= threshold and p not in I]
        zm = min(known_small_z) if known_small_z else max(1249, threshold)
        ensure(IL == set(n["IL"]) and Ms == set(n["Ms"]) and c5 == n["c5"] and zm == n["zm"], ("bound data", index))
        lower = Fraction(626, 625) * prod(A(p) for p in I)
        upper = Fraction(2**32 + 1, 2**32) * Fraction(626, 625) * prod(beta[p] for p in IL)
        upper *= prod(B(p) for p in Ms) * Fraction(2048, 2047) * B(zm)**(3 - c5)
        ensure(c5 <= 3 and Fraction(n["lower"]) == lower and Fraction(n["upper"]) == upper, ("exact bound", index))
        COUNTS[n["status"]] += 1
        if n["status"] == "lower_contradiction":
            ensure(lower >= 2, ("abundance closure", index))
            lower_gaps.append((lower - 2, index))
        elif n["status"] == "upper_contradiction":
            ensure(lower < 2 and upper < 2, ("upper closure", index))
            upper_gaps.append((2 - upper, index))
        else:
            ensure(n["status"] == "branch" and lower < 2 <= upper, ("unresolved/invalid branch", index))
            p = n["branch_prime"]
            ensure(prime(p) and p >= threshold and p not in I and p != 5, ("branch prime", index))
            J = saturation(I, p)
            ensure(not violations(I, threshold, J), ("obstructed branch", index))
            omitted = {r["p"]: r["reason"] for r in n["omitted"]}
            expected_omitted = {q for q in range(threshold, p) if prime(q) and q not in I and q != 5}
            ensure(len(omitted) == len(n["omitted"]) and set(omitted) == expected_omitted, ("branch interval gap", index))
            for q, reason in omitted.items():
                validate_recorded_reason(I, threshold, q, reason)
                COUNTS["branch_prime_obstructions"] += 1
            for name, child_I, sign in (("exclude_child", I, -1), ("include_child", J, 1)):
                child = nodes[n[name]]
                ensure(set(child["I"]) == child_I and child["threshold"] == p + 1
                       and child["path"] == n["path"] + [sign * p], ("edge", index, name))
                frontier.append(n[name])
    ensure(reached == set(range(len(nodes))), "unreachable nodes")
    observed_stats = {k: COUNTS[k] for k in tree["stats"]}
    ensure(observed_stats == tree["stats"] and len(nodes) == 2 * COUNTS["branch"] + 1, "tree count")
    sources = [TREE, HERE / "discover.py", Path(__file__)]
    canonical_names = [
        "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean",
        "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean",
        "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean",
    ]
    sources.extend(HERE.parent / "ancestors" / n for n in canonical_names)
    report = {
        "audited_at_utc": datetime.now(timezone.utc).isoformat(),
        "q": 7841, "finite_tree_audit_passed": True,
        "lean_checked": False, "official_checked": False, "target_complete": False,
        "method": "Independent trial division, whole-set successor saturation, exhaustive finite interval and Fraction checks; does not import discover.py",
        "sha256": {str(p.relative_to(HERE.parent)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        "counts": dict(COUNTS), "nodes": len(nodes),
        "narrowest_upper_gap": {"index": min(upper_gaps)[1], "exact": str(min(upper_gaps)[0]), "float": float(min(upper_gaps)[0])},
        "narrowest_lower_gap": {"index": min(lower_gaps)[1], "exact": str(min(lower_gaps)[0]), "float": float(min(lower_gaps)[0])},
        "base_successor_factorizations": {str(p): factor(p + 1) for p in sorted(BASE)},
        "required_hypotheses": ["hP: every p in P is prime and p != 2", "hP5: 5 not in P", "exact balance E with 5^4", "5 divides 2^m+1", "m >= 32", "470461 divides 2^m+1"],
        "formal_obligations": ["prove master5 variant with exponent 3-c5 using seed 5 and budget_kernel5", "prove weighted abundance lower bound for arbitrary known subset", "certify all prime facts, closure contradictions, beta functions, threshold branches and rational inequalities in Lean"],
        "notes": ["Original master5 alone has exponent 4-c5 and does not justify this tree", "discover.py docstring says unchanged master5, which is inaccurate for --n-five-budget", "The helper result requires hP5 and m>=32, unlike a balance-only collision helper"],
    }
    (HERE / "audit-tree-budget.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("finite_tree_audit_passed", "lean_checked", "nodes", "counts", "narrowest_upper_gap", "narrowest_lower_gap")}, indent=2))


if __name__ == "__main__":
    main()
