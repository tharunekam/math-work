"""Regenerate LP dual multipliers; verify_q7_pair_duals.py checks them without this solver."""
import json
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from verify_q7_pair_duals import reconstruct, pair_model, verify


def generate():
    edges, kept, faces = reconstruct()
    certificates = []
    for i, j in combinations(range(7), 2):
        rows, score, candidate_score = pair_model(edges, kept, faces, i, j)
        row_ids, columns, data = [], [], []
        for k, (row, rhs) in enumerate(rows):
            for t, c in row:
                row_ids.append(k)
                columns.append(t)
                data.append(c)
        matrix = coo_matrix((data, (row_ids, columns)), shape=(len(rows), len(score))).tocsr()
        result = linprog([-s for s in score], A_ub=matrix, b_ub=[rhs for _, rhs in rows],
                         bounds=(0, 1), method='highs')
        assert result.success and abs(result.fun + candidate_score) < 0.001
        multipliers = [Fraction(-float(w)).limit_denominator(4096) for w in result.ineqlin.marginals]
        den = lcm(*(f.denominator for f in multipliers))
        certificates.append(dict(pair=[i, j], denominator=den, numerators=[int(f*den) for f in multipliers]))
    output = Path(__file__).with_name('q7_pair_duals.json')
    output.write_text('[\n' + ',\n'.join(json.dumps(c, separators=(',', ':')) for c in certificates) + '\n]\n')
    verify()


if __name__ == '__main__':
    generate()
