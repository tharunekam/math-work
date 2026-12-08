"""Certify small-prime valuations on each of the nine 53791 support rows.

Verification uses only integer arithmetic, fractions and the standard library.
Optional regeneration of the list of nonnegative multipliers uses SciPy.
"""
import argparse
import hashlib
import json
import runpy
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path("research/erdos1052/prime41-tail")
BASE = {3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191, 53791}
LOW = 10**9
CUTOFF = 10**12


def valuation(n, prime):
    result = 0
    while n % prime == 0:
        n //= prime
        result += 1
    return result


def constraints(children):
    result = {}
    for p in sorted(children):
        for q in sorted(children[p]):
            result[f"closure/{p}/{q}"] = ({p: 1, q: -1}, 0)
    for q in sorted(children):
        parents = {p: 1 for p in children if q in children[p]}
        if parents:
            result[f"supply/{q}"] = (parents, 0 if q == 5 else 1)
    return result


def generate(system, weights, intervals):
    import numpy as np
    from scipy.optimize import linprog
    ps = sorted(weights)
    matrix = [[row.get(p, 0) for p in ps] for row, _ in system.values()]
    result = linprog(-np.array([weights[p] for p in ps], dtype=float),
                     A_ub=matrix, b_ub=[b for _, b in system.values()],
                     bounds=[intervals[p] for p in ps], method="highs")
    assert result.success
    dual = {}
    for label, coefficient in zip(system, result.ineqlin.marginals, strict=True):
        candidate = Fraction(-float(coefficient)).limit_denominator(100000)
        if candidate:
            dual[label] = str(candidate)
    return dual


def certify(system, weights, intervals, witness, expected, multipliers):
    # Each inequality has the form A_j x <= b_j. Subtract their weighted
    # sum from the objective and maximize the remaining linear form on the box.
    remainder = weights.copy()
    bound = Fraction(0)
    for label, value in multipliers.items():
        coefficient = Fraction(value)
        assert coefficient >= 0
        row, rhs = system[label]
        bound += coefficient * rhs
        for p, entry in row.items():
            remainder[p] -= coefficient * entry
    bound += sum(max(c * intervals[p][0], c * intervals[p][1])
                 for p, c in remainder.items())
    assert len(set(witness)) == len(witness) and set(witness) <= weights.keys()
    point = {p: int(p in witness) for p in weights}
    assert all(lo <= point[p] <= hi for p, (lo, hi) in intervals.items())
    assert all(sum(c * point[p] for p, c in row.items()) <= rhs
               for row, rhs in system.values())
    attained = sum(weights[p] for p in witness)
    assert attained == expected == bound, (attained, expected, bound)
    return attained


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue", type=Path, default=ROOT / "source-certificate.json")
    parser.add_argument("--verifier", type=Path,
                        default=ROOT / "support-continuations-2119/verify53791-independent.py")
    parser.add_argument("--bounds", type=Path, default=HERE / "valuation-bounds.json")
    parser.add_argument("--dual", type=Path, default=HERE / "valuation-dual.json")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run Python without -O so all certificate checks execute")
    independent = runpy.run_path(str(args.verifier))
    source = args.catalogue.read_bytes()
    children = independent["catalogue"](json.loads(source))
    audit = independent["audit"](children)
    data = json.loads(args.bounds.read_text())
    assert hashlib.sha256(source).hexdigest() == data["source_sha256"]
    assert len(children) == 305 and data["cutoff"] == CUTOFF and data["low_cutoff"] == LOW
    fixed = BASE | set(audit["additional_forced"])
    patterns = [sorted(fixed | set(row)) for row in audit["residual_patterns"]]
    assert [row["low"] for row in data["rows"]] == patterns and len(patterns) == 9
    system = constraints(children)
    if args.generate:
        duals = [{} for _ in patterns]
    else:
        duals = json.loads(args.dual.read_text())
    assert len(duals) == len(patterns)
    results = []
    for row, dual in zip(data["rows"], duals, strict=True):
        bounds = {p: ((int(p in row["low"]),) * 2 if p <= LOW else (0, 1))
                  for p in children}
        current = {}
        for t in (2, 41):
            weights = {p: valuation(p+1, t) for p in children}
            claim = row["weights"][str(t)]
            if args.generate:
                dual[str(t)] = generate(system, weights, bounds)
            current[t] = certify(system, weights, bounds, claim["supplier_only_witness"],
                                 claim["certified_upper"], dual[str(t)])
        results.append(current)
    if args.generate:
        args.dual.write_text(json.dumps(duals, separators=(",", ":"), indent=1) + "\n")
    maxima = {t: max(row[t] for row in results) for t in (2, 41)}
    assert maxima == {2: 338, 41: 38}
    assert all(maxima[t] == data[f"maximum_small_{t}_valuation"] for t in maxima)
    print(json.dumps({"rows": results, "maxima": maxima, "catalogue_primes": len(children),
                      "linear_inequalities": len(system), "exact_certificates_checked": 18,
                      "attaining_binary_witnesses_checked": 18}, indent=2))


if __name__ == "__main__":
    main()
