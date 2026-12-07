"""Exact integer separating vectors for four-point attachment and arc marginals."""
import json
from math import comb
from pathlib import Path
import warnings
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, hstack
warnings.filterwarnings('ignore', message='Unrecognized options detected')
ROOT = Path(__file__).resolve().parent

from pair_model import build
def solve(entry, small):
    rows, maxima = build(entry, small)
    matrix = np.zeros((len(rows), len(maxima)))
    bounds = np.array([bound for row, bound in rows], dtype=float)
    for index, (row, bound) in enumerate(rows):
        for column, value in row.items():
            matrix[index, column] = value
    scales = np.maximum(1, np.max(abs(matrix), axis=1))
    normalized = matrix / scales[:, None]
    answer = linprog(np.r_[np.zeros(len(maxima)), 1],
                     A_ub=np.c_[normalized, -np.ones(len(rows))], b_ub=bounds / scales,
                     bounds=(0, None), method='highs-ds', options={'threads': 1})
    result = {'index': entry['index'], 'small': small, 'status': answer.status,
              'phase': float(answer.fun) if answer.fun is not None else None}
    if answer.success and answer.fun > 1e-8:
        weights = -answer.ineqlin.marginals / scales
        for factor in (10**6, 10**8, 10**10, 10**12):
            certificate = [(index, int(round(factor * value))) for index, value in enumerate(weights)
                           if round(factor * value) > 0]
            left = [0] * len(maxima)
            right = 0
            for index, weight in certificate:
                row, bound = rows[index]
                right += weight * bound
                for column, value in row.items():
                    left[column] += weight * value
            lower = sum(min(value, 0) * maximum for value, maximum in zip(left, maxima))
            if lower > right:
                result.update(certificate=certificate, gap=lower - right)
                break
    return result

if __name__ == '__main__':
    data = json.loads((ROOT / 'types.json').read_text())
    results = [solve(entry, small) for entry in data for small in range(3)]
    (ROOT / 'pair-certificates.json').write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps({'cases': len(results), 'excluded': sum('gap' in item for item in results),
                      'survivors': [[item['index'], item['small']] for item in results if 'gap' not in item]}))
