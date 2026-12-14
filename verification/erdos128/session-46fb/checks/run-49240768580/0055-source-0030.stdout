"""Extend W9061604's exact donor search using all globally feasible halves.

Original engine/reconstruction: cab699ae1168696a0bef6ff3be234429737df6b2.
Session: sess-20261211-2255-82f0. This is a numerical certificate generator;
only the unchanged independent Fraction verifier validates its output.

The original 220-column and mean-energy 0.11 cutoffs are removed. We first
test the original two-cell partition, then save unresolved moment matrices
for independent cut analysis. No symmetry or ordering assumptions are added.
"""
from pathlib import Path
import ast
import sys
import json
import time
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
INPUTS = HERE.parents[1] / 'inputs'
sys.path.insert(0, str(INPUTS))

# Load unchanged definitions, while withholding only the final search driver.
# argparse reads the original --alpha/--mask/--heavy/--output options.
source = ast.parse((INPUTS / 'rlt_search.py').read_text())
stop = next(i for i, s in enumerate(source.body)
            if isinstance(s, ast.Assign) and any(isinstance(t, ast.Name) and
               t.id == 'out' for t in s.targets))
source.body = source.body[:stop]
engine = {'__name__': 'original_rlt_definitions'}
exec(compile(source, str(INPUTS / 'rlt_search.py'), 'exec'), engine)
np = engine['np']
A, B, n = (engine[x] for x in ('A', 'B', 'n'))
args, Engine, exact_rlt = (engine[x] for x in ('args', 'Engine', 'exact_rlt'))
linprog, csr_matrix = (engine[x] for x in ('linprog', 'csr_matrix'))
from itertools import combinations_with_replacement


def safe_lower_bound(e, a):
    """Keep Fraction numerators as Python ints, avoiding np.int64 overflow.

    The original helper's Fraction(np.int64) kept fixed-width numerators;
    larger rational square-cut duals exposed that reconstruction-only bug.
    The independent verifier still replays every resulting dual exactly.
    """
    a = [F(int(x)) for x in a]
    z = e.opt([float(q) for q in a])
    mul = [c for c in map(engine['frac'], z[2])]
    normals = [[F(int(v)) for v in r] for r, _ in e.bounds]
    slack = [x - mul[0] - sum(m * r[i] for m, r in zip(mul[1:], normals))
             for i, x in enumerate(a)]
    mul[0] += min(F(0), min(slack))
    return (mul[0] + sum(m * F(b) for m, (_, b) in zip(mul[1:], e.bounds)),
            [[i, str(q)] for i, q in enumerate(mul) if q])


engine['lower_bound'] = safe_lower_bound


def complete_rlt(e, xs):
    start = time.perf_counter()
    sums = B @ xs.T
    feasible = ((sums.max(axis=1)[:, None] <= 0.5 + 1e-8)
                & np.column_stack([np.min(sums + xs[:, j], axis=1) >= 0.5 - 1e-8
                                   for j in range(n)]) & (B == 0))
    raw = np.argwhere(feasible)
    candidates, used = [], {}
    ii, jj = np.triu_indices(n)

    def vector(mat):
        return np.asarray(mat[ii, jj] + mat[jj, ii] * (ii != jj), float)

    for mask, p in raw:
        for m, ceil in ((mask, True), (mask | 1 << p, False)):
            if (m, ceil) not in used:
                opt = e.opt(-B[m] if ceil else B[m])
                used[m, ceil] = opt is not None and opt[0] >= (-0.5 if ceil else 0.5) - 1e-8
            if not used[m, ceil]:
                break
        else:
            I = B[mask]
            v = I * A[p]
            K = A * I[:, None] * I[None, :] - np.outer(I, v) - np.outer(v, I)
            K = K + (v[:, None] + v[None, :]) * 0.5
            candidates.append((int(mask), int(p), vector(K)))
    print(json.dumps({'phase': 'candidates', 'sampled_feasible': len(raw),
                      'all_cell_feasible': len(candidates), 'capacity_lps': len(used),
                      'seconds': time.perf_counter() - start}), flush=True)
    if not candidates:
        return None
    normals = np.vstack((np.eye(n, dtype=int), np.asarray([
        np.asarray(a, dtype=float) - float(b) for a, b in e.bounds])))
    ids = np.asarray([(i, j) for i, j in combinations_with_replacement(range(len(normals)), 2)
                      if j >= n])
    rows = (normals[ids[:, 0], :][:, ii] * normals[ids[:, 1], :][:, jj]
            + normals[ids[:, 0], :][:, jj] * normals[ids[:, 1], :][:, ii] * (ii != jj))
    model = np.vstack((np.c_[-rows, np.zeros(len(rows))],
                       np.c_[-np.asarray([q for _, _, q in candidates]), np.ones(len(candidates))]))
    res = linprog(np.r_[np.zeros(len(ii)), -1], A_ub=csr_matrix(model), b_ub=np.zeros(len(model)),
                  A_eq=[np.r_[vector(np.ones((n, n))), 0]], b_eq=[1],
                  bounds=[(0, None)] * len(ii) + [(None, None)], method='highs')
    if not res.success:
        print(json.dumps({'phase': 'rlt_failed', 'message': res.message}), flush=True)
        return None
    return -res.fun, candidates, ids, res


def probe(e, name):
    eye = np.eye(n, dtype=int)
    xs = np.asarray([e.opt(s * row)[1] for s in (1, -1) for row in eye])
    result = complete_rlt(e, xs)
    record = {'name': name, 'alpha': str(args.alpha), 'rows': [
        [list(map(int, a)), str(b)] for a, b in e.bounds]}
    if result is None:
        record['status'] = 'no_feasible_half'
        cert = None
    else:
        record['bound'] = result[0]
        record['candidates'] = len(result[1])
        ii, jj = np.triu_indices(n)
        Y = np.zeros((n, n))
        Y[ii, jj] = result[3].x[:-1]
        Y[jj, ii] = Y[ii, jj]
        record.update(moment=Y.tolist(), adjacency=A.tolist(), target=0.04)
        cert = exact_rlt(e, result) if result[0] <= 0.040000003 else None
        record['status'] = 'exact_leaf' if cert is not None else 'unresolved'
    (args.output.parent / (args.output.stem + '-' + name + '.json')).write_text(
        json.dumps(record, indent=2, allow_nan=False) + '\n')
    print(json.dumps({k: v for k, v in record.items() if k not in ('rows', 'moment', 'adjacency')}), flush=True)
    return cert


def main():
    args.output.parent.mkdir(parents=True, exist_ok=True)
    e = Engine(args.alpha)
    if args.order:
        raise SystemExit('No additional order assumptions permitted for this scope.')
    start = time.perf_counter()
    root = probe(e, 'root')
    if root is not None:
        tree = ['r', root]
    else:
        original = json.loads((INPUTS / 'd1-alternate-heavy/alpha-71-200.json').read_text())['tree']
        assert original[0] == 'b'
        normal = np.asarray(original[1], dtype=int)
        rhs = F(original[2])
        e.add(normal, rhs)
        left = probe(e, 'original-ge')
        e.pop()
        e.add(-normal, -rhs)
        right = probe(e, 'original-le')
        e.pop()
        if left is None or right is None:
            print(json.dumps({'status': 'incomplete', 'seconds': time.perf_counter() - start}), flush=True)
            return 2
        tree = ['b', list(map(int, normal)), str(rhs), ['r', left], ['r', right]]
    args.output.write_text(json.dumps({'alpha': str(args.alpha), 'orientation': [], 'tree': tree}, separators=(',', ':')))
    print(json.dumps({'status': 'exact_candidate', 'output': str(args.output),
                      'seconds': time.perf_counter() - start}), flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
