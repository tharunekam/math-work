#!/usr/bin/env python3
"""Bounded mixed-integer search for stronger finite Pell residue filters.

Solver bounds are heuristic diagnostics here, never mathematical certificates.
Every selected residue class is rebuilt and exactly checked before scanning.
"""
import argparse
import hashlib
import json
import math
import os
import time
from pathlib import Path

os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_array
import scipy

from pell_cover import crt, shifts_through
from prepare_scan import prepare_records


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--parity', type=int, choices=(0, 1), required=True)
    ap.add_argument('--seconds', type=float, default=90)
    ap.add_argument('--output', type=Path, required=True)
    a = ap.parse_args()
    root = Path(__file__).resolve().parent
    upper, lower, budget = 2**64-1, 10**18+1, (2**64-1)//4000
    shifts = shifts_through(upper, a.parity, positive_indices=True)
    periods = json.loads((root/'small-prime-periods.json').read_text())
    primes = sorted({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
                     *(r['p'] for r in periods if r['period'] <= 80 and r['p'] <= 257)})
    assert all(all(q % d for d in range(2, math.isqrt(q)+1)) for q in primes)
    old = json.loads((root/'positive-band-5.filters.json').read_text())[a.parity]
    assert old['n_parity'] == a.parity
    seed = dict(zip(old['patterns'][0]['moduli'], old['patterns'][0]['residues']))
    choices = [(q, residue) for q in primes for residue in sorted({s % q for s in shifts})]
    index = {x: i for i, x in enumerate(choices)}
    ns, nc = len(shifts), len(choices)
    rows, cols, vals = [], [], []
    lb, ub = [], []
    for row, s in enumerate(shifts):
        for q in primes:
            rows.append(row); cols.append(index[(q, s % q)]); vals.append(1.)
        rows.append(row); cols.append(nc+row); vals.append(1.)
        lb.append(1.); ub.append(np.inf)
    for q in primes:
        row = len(lb)
        for residue in {s % q for s in shifts}:
            rows.append(row); cols.append(index[(q, residue)]); vals.append(1.)
        lb.append(0.); ub.append(1.)
    row = len(lb)
    for i, (q, residue) in enumerate(choices):
        rows.append(row); cols.append(i); vals.append(math.log(q))
    lb.append(0.); ub.append(math.log(budget/2))
    matrix = coo_array((vals, (rows, cols)), shape=(len(lb), nc+ns)).tocsc()
    # A total tie preference below1 cannot outweigh one integer uncovered shift.
    costs = np.r_[[-0.001 if seed.get(q) == r else 0. for q, r in choices], np.ones(ns)]
    integ = np.r_[np.ones(nc, dtype=np.uint8), np.zeros(ns, dtype=np.uint8)]
    start = time.monotonic()
    result = milp(costs, integrality=integ, bounds=Bounds(np.zeros(nc+ns), np.ones(nc+ns)),
                  constraints=LinearConstraint(matrix, np.array(lb), np.array(ub)),
                  options={'time_limit': a.seconds, 'mip_rel_gap': 0.005, 'presolve': True,
                           'threads': 1, 'disp': False})
    report = {'status': int(result.status), 'solver_message': result.message,
              'seconds': time.monotonic()-start, 'scipy_version': scipy.__version__,
              'parity': a.parity, 'candidate_primes': primes, 'variables': nc+ns,
              'constraints': len(lb), 'budget': str(budget),
              'prior_best_survivors': old['patterns'][0]['unfiltered_shift_count'],
              'proof_of_any_mathematical_claim': False,
              'floating_point_solver_output_requires_exact_rebuild': True,
              'incumbent': result.x is not None}
    for field in ['fun', 'mip_gap', 'mip_dual_bound', 'mip_node_count']:
        val = getattr(result, field, None)
        report[field] = float(val) if val is not None else None
    if result.x is not None:
        selected = [(q, r) for (q, r), i in index.items() if result.x[i] > 0.5]
        assert len({q for q, r in selected}) == len(selected)
        moduli = [2, *(q for q, r in selected)]
        residues = [a.parity, *(r for q, r in selected)]
        value, modulus = crt(residues, moduli)
        assert modulus <= budget, 'Floating point budget violated: do not emit a scan'
        survivors = [s for s in shifts if all(s % q != r for q, r in zip(moduli, residues))]
        pattern = {'moduli': moduli, 'residues': residues, 'crt_value': value,
                   'crt_modulus': modulus, 'unfiltered_shift_count': len(survivors),
                   'unfiltered_shifts': survivors}
        record = {'target': 'oeis-a154536', 'n_parity': a.parity,
                  'indices_lower_bound': 1, 'upper_bound': upper,
                  'eligible_distinct_shift_count': len(shifts),
                  'shift_sha256': hashlib.sha256(json.dumps(shifts, separators=(',', ':')).encode()).hexdigest(),
                  'patterns': [pattern], 'status': 'PRIVATE_FINITE_SEARCH_FILTER_NOT_A_PROOF'}
        scan, summary = prepare_records([record], lower, upper)
        a.output.with_suffix('.filters.json').write_text(json.dumps([record], separators=(',', ':'))+'\n')
        a.output.with_suffix('.txt').write_text(scan)
        report.update({'survivors': len(survivors),
                       'heuristic_prime_exposure': len(survivors)*math.prod(q/(q-1) for q in moduli),
                       'modulus': str(modulus), 'maximum_visits': (upper-lower)//modulus+1,
                       'scan_input_sha256': hashlib.sha256(scan.encode()).hexdigest()})
    a.output.with_suffix('.diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
