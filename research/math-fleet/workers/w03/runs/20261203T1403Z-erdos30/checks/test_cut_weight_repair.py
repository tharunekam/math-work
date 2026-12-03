"""Can nonuniform cyclic-cut weights repair the fixed-size block model?

The only variables are the B probabilities on partition offsets. Each block
still contains a uniform r-element subset, independently of other blocks.
All coefficients are exact integer multiples of a common denominator.
Numerical LP output is accepted only after an exact rational primal or dual
certificate check. Finite feasibility/infeasibility is not extrapolated.
"""

import sys
sys.dont_write_bytecode = True

from datetime import datetime, timezone
from fractions import Fraction
from math import lcm
from pathlib import Path
import argparse
import json

import numpy as np
from scipy.optimize import linprog


def coefficient_matrix(t, distances=None):
    B = t*t*(t+1)+1
    N, r = t*B, t+1
    p = Fraction(r, B)
    p2 = Fraction(r*(r-1), B*(B-1))
    p3 = Fraction(r*(r-1)*(r-2), B*(B-1)*(B-2))
    # For a fixed offset and z in block b, let S,C count all same/cross
    # ordinary d-pairs, A_b,C_b count pairs inside/incident to block b,
    # and s_z,c_z count same/cross d-pairs incident to z. Then the margin is
    # p*p2*S + p^3*C -p +(p3-p*p2)*A_b +(p*p2-p^3)*C_b
    #                    +(p2-p3)*s_z +(p^2-p*p2)*c_z.
    coefficients = [p*p2, p**3, -p, p3-p*p2, p*p2-p**3,
                    p2-p3, p*p-p*p2]
    denominator = lcm(*(x.denominator for x in coefficients))
    c = [int(x*denominator) for x in coefficients]
    ds = list(range(1, N)) if distances is None else list(distances)
    M = np.empty((N*len(ds), B), dtype=np.int64)
    positions = np.arange(N)
    for offset in range(B):
        blocks = ((positions-offset) % N)//B
        for di, d in enumerate(ds):
            left, right = blocks[:-d], blocks[d:]
            same = left == right
            crossing = ~same
            S = int(np.count_nonzero(same))
            C = N-d-S
            A_b = np.bincount(left[same], minlength=t)
            C_b = np.bincount(left[crossing], minlength=t)+np.bincount(right[crossing], minlength=t)
            s_z = np.zeros(N, dtype=np.int64)
            c_z = np.zeros(N, dtype=np.int64)
            s_z[:-d] += same
            s_z[d:] += same
            c_z[:-d] += crossing
            c_z[d:] += crossing
            M[di*N:(di+1)*N, offset] = (
                c[0]*S+c[1]*C+c[2]
                +c[3]*A_b[blocks]+c[4]*C_b[blocks]
                +c[5]*s_z+c[6]*c_z)
    return {"t": t, "B": B, "N": N, "r": r, "k": t*r,
            "denominator": denominator, "distances": ds}, M


def rational_probabilities(vector, common_denominator=10**12):
    # A single denominator prevents independent rational approximants from
    # producing enormous least-common-multiple certificates on normalization.
    values = [max(round(float(x)*common_denominator), 0) for x in vector]
    total = sum(values)
    assert total > 0
    return [Fraction(x, total) for x in values]


def solve(t, distances=None):
    metadata, M = coefficient_matrix(t, distances)
    B, N = metadata['B'], metadata['N']
    # Sanity-check exact uniform-cut coefficients against the independently
    # classified partition experiment, wherever those old rows are available.
    prior_path = Path(__file__).resolve().parent/'block-localizer-results.json'
    old = json.loads(prior_path.read_text())['results'] if prior_path.exists() else []
    if 1 in metadata['distances']:
        index = metadata['distances'].index(1)*N
        for row in old:
            if row['t'] == t:
                actual = Fraction(sum(int(x) for x in M[index+row['z']]), B*metadata['denominator'])
                assert actual == Fraction(row['violation_margin']), (t, row, actual)

    # Minimize the worst unscaled numerator margin. Negative optimum would
    # strictly satisfy every localizer; positive optimum rules out cut repair.
    objective = np.zeros(B+1)
    objective[-1] = 1
    constraints = np.column_stack((M.astype(float), -np.ones(M.shape[0])))
    normalization = np.append(np.ones(B), 0.0).reshape(1, -1)
    lp = linprog(objective, A_ub=constraints, b_ub=np.zeros(M.shape[0]),
                 A_eq=normalization, b_eq=[1.0],
                 bounds=[(0, None)]*B+[(None, None)], method='highs',
                 options={'dual_feasibility_tolerance': 1e-9,
                          'primal_feasibility_tolerance': 1e-9})
    report = {**metadata, 'constraint_count': int(M.shape[0]),
              'solver_status': int(lp.status), 'solver_message': lp.message,
              'exact_status': 'not certified'}
    uniform_sums = M.sum(axis=1)
    uniform_worst_index = int(np.argmax(uniform_sums))
    report['uniform_cut_worst_margin'] = str(Fraction(int(uniform_sums[uniform_worst_index]), B*metadata['denominator']))
    report['uniform_cut_worst_at'] = {'d': metadata['distances'][uniform_worst_index//N], 'z': uniform_worst_index % N}
    if not lp.success:
        return report
    report['numerical_worst_margin'] = float(lp.fun/metadata['denominator'])

    # Attempt the inexpensive exact dual certificate first when the numerical
    # optimum is positive. It only uses the sparse active constraints.
    dual_float = -lp.ineqlin.marginals
    dual_active = [i for i, x in enumerate(dual_float) if x > 1e-10]
    if lp.fun > 0 and dual_active:
        dual = rational_probabilities([dual_float[i] for i in dual_active])
        column_values = [sum(w*int(M[i, j]) for i, w in zip(dual_active, dual)) for j in range(B)]
        if min(column_values) > 0:
            report['exact_status'] = 'infeasible for every cut-weight distribution in this fixed-block family'
            report['dual_certificate'] = [
                {'d': metadata['distances'][i//N], 'z': i % N, 'weight': str(w)}
                for i, w in zip(dual_active, dual) if w]
            report['dual_margin_at_each_offset'] = [str(x/metadata['denominator']) for x in column_values]
            report['exact_minimum_separation'] = str(min(column_values)/metadata['denominator'])
            return report

    weights = rational_probabilities(lp.x[:-1])
    active_weights = [(j, w) for j, w in enumerate(weights) if w]
    worst = None
    worst_index = None
    for i, row in enumerate(M):
        value = sum(int(row[j])*w for j, w in active_weights)
        if worst is None or value > worst:
            worst, worst_index = value, i
    report['rational_primal_worst_margin'] = str(worst/metadata['denominator'])
    report['rational_primal_worst_at'] = {
        'd': metadata['distances'][worst_index//N], 'z': worst_index % N}
    if worst <= 0:
        report['exact_status'] = 'feasible for all tested localizers'
        report['exact_cut_weights'] = [{'offset': j, 'weight': str(w)} for j, w in active_weights]
        return report

    return report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--t', type=int, nargs='+', default=[2, 3])
    parser.add_argument('--d1-only', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    for t in args.t:
        report = solve(t, [1] if args.d1_only else None)
        report['checked_utc'] = datetime.now(timezone.utc).isoformat()
        report['scope'] = 'Only nonuniform cut weights with fixed equal block occupancy. No subset enumeration and no extrapolation to an infinite family.'
        suffix = 'd1' if args.d1_only else 'all-d'
        path = root/f'cut-weight-repair-t{t}-{suffix}.json'
        path.write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps({k: report[k] for k in ['t', 'B', 'N', 'constraint_count', 'exact_status', 'numerical_worst_margin'] if k in report}, indent=2), flush=True)


if __name__ == '__main__':
    main()
