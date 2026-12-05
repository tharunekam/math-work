"""Find exact integer row contradictions for the H4382 six-deletion survivors.

Usage: python derive_six_duals.py horizon-4382.json survivors.tsv duals.json.gz
Only discovery uses SciPy. Check the output with check_six_duals.py.
"""
import gzip
import json
import sys
from fractions import Fraction
from math import gcd, isqrt, lcm
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def integer_witness(weights, matrix, rhs, lower_box, upper_box):
    """Use physical rows only and cancel the exact residual with box bounds."""
    nonzero = [(i, w) for i, w in enumerate(weights) if w > 1e-10]
    rational = [(i, Fraction(float(w)).limit_denominator(1000)) for i, w in nonzero]
    denominator = lcm(*(w.denominator for _, w in rational))
    guesses = [[(i, int(w * denominator)) for i, w in rational]]
    guesses.extend([(i, round(float(w) * scale)) for i, w in nonzero]
                   for scale in (10**5, 10**8, 10**11))
    for guess in guesses:
        coefficients = [0] * matrix.shape[1]
        total = 0
        rows = []
        for i, w in guess:
            if not w:
                continue
            rows.append((i, w))
            total += w * int(rhs[i])
            for j in np.flatnonzero(matrix[i]):
                coefficients[j] += w * int(matrix[i, j])
        for j, g in enumerate(coefficients):
            if g > 0:
                rows.append((len(rhs) + j, g))
                total -= g * int(lower_box[j])
            elif g < 0:
                rows.append((len(rhs) + len(coefficients) + j, -g))
                total -= g * int(upper_box[j])
        if total < 0:
            factor = gcd(*(w for _, w in rows))
            return [(i, w // factor) for i, w in rows], total // factor
    raise ArithmeticError("failed to recover a strictly negative integer bound")


def prove(matrix, rhs, row_names, free):
    width = len(free)
    identity = np.eye(width, dtype=np.int8)
    full = np.vstack((matrix, -identity, identity))
    names = row_names + [("min", int(x)) for x in free] + [("max", int(x)) for x in free]

    def visit(lb, ub):
        bounds = np.concatenate((rhs, -lb, ub))
        dual = linprog(np.ones(len(bounds)), A_eq=full.T, b_eq=np.zeros(width),
                       A_ub=bounds[None, :], b_ub=[-1], bounds=(0, None), method="highs")
        if dual.success:
            rows, total = integer_witness(dual.x[:len(rhs)], matrix, rhs, lb, ub)
            return {"certificate": [[*names[i], w] for i, w in rows], "rhs": total}
        if dual.status != 2:
            raise RuntimeError(dual.message)
        primal = linprog(np.zeros(width), A_ub=matrix, b_ub=rhs,
                         bounds=list(zip(lb, ub)), method="highs")
        if not primal.success:
            raise RuntimeError(primal.message)
        candidates = [j for j in range(width) if lb[j] < ub[j]]
        if not candidates:
            raise ValueError("feasible Boolean assignment")
        j = max(candidates, key=lambda i: min(primal.x[i], 1 - primal.x[i]))
        if min(primal.x[j], 1 - primal.x[j]) < 1e-8:
            raise ValueError("feasible Boolean assignment or unresolved numerical degeneracy")
        ub0, lb1 = ub.copy(), lb.copy()
        ub0[j], lb1[j] = 0, 1
        return {"split": int(free[j]), "zero": visit(lb, ub0), "one": visit(lb1, ub)}

    return visit(np.zeros(width, dtype=int), np.ones(width, dtype=int))


def main():
    witness, seeds, output = map(Path, sys.argv[1:])
    original = json.loads(witness.read_text())
    h, points = original["horizon"], np.array(original["elements"])
    indices = np.arange(h + 1)
    k = np.array([(n + 1).bit_length() - 1 for n in range(h + 1)])
    radius = np.array([1 + isqrt(max(0, int(v) - 1)) for v in k])
    lo, hi = 2 * (k - radius), 2 * (k + radius)
    donor = np.zeros(h + 1, dtype=bool)
    donor[points] = True
    original_counts = np.convolve(donor.astype(int), donor.astype(int))[:h + 1]
    cases = []
    for line in seeds.read_text().splitlines():
        *deleted, expected = map(int, line.split())
        assert len(set(deleted)) == 6 and h == 4382
        base = donor.copy()
        base[deleted] = False
        counts = original_counts.copy()
        for d in deleted:
            ns = d + points
            valid = ns <= h
            counts[ns[valid]] -= (1 + base[points[valid]]).astype(int)
        allowed = ~donor.copy()
        allowed[h] = False
        for n in indices[64:][counts[64:] + 2 > hi[64:]]:
            complements = n - points
            allowed[complements[(complements >= 0) & base[points]]] = False
            if n % 2 == 0 and counts[n] == hi[n]:
                allowed[n // 2] = False
        free = np.flatnonzero(allowed)
        assert len(free) == expected and 2 * min(free) > h
        x = indices[64:, None] - free[None, :]
        incidence = (base[x.clip(0, h)] & (x >= 0)).astype(np.int8)
        lower, upper = (lo[64:] - counts[64:] + 1) // 2, (hi[64:] - counts[64:]) // 2
        floors, ceilings = lower > 0, upper < incidence.sum(axis=1)
        matrix = np.vstack((-incidence[floors], incidence[ceilings]))
        rhs = np.concatenate((-lower[floors], upper[ceilings]))
        names = [("floor", int(n)) for n in indices[64:][floors]]
        names.extend(("ceiling", int(n)) for n in indices[64:][ceilings])
        cases.append({"deleted": deleted, "eligible": expected,
                      **prove(matrix, rhs, names, free)})
    payload = "[\n" + ",\n".join(json.dumps(c, separators=(",", ":")) for c in cases) + "\n]\n"
    output.write_bytes(gzip.compress(payload.encode(), mtime=0))
    print(f"wrote {len(cases)} integer proof trees")


if __name__ == "__main__":
    main()
