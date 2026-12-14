"""Separate globally nonnegative integer squares in the lifted RLT model.

Session sess-20261211-2255-82f0. A q leaf contains original nonnegative
facet products, feasible half mixtures, and separate integer-form squares.
No sign premise is imposed on a square's linear form. Numerical eigenvectors
only choose integer vectors; all final coefficients require exact validation.
"""
import recursive_complete as r
from fractions import Fraction as F
import json

c, np = r.c, r.np
n = c.n
base_rlt = c.complete_rlt
ii, jj = np.triu_indices(n)


def product(a, b):
    return [a[i]*b[j] + (a[j]*b[i] if i != j else 0)
            for i in range(n) for j in range(i, n)]


def sos_rlt(e, xs):
    old = base_rlt(e, xs)
    if old is None:
        return None
    ub, candidates, ids, res = old
    normals = np.vstack((np.eye(n, dtype=int), np.asarray([
        np.asarray(a, dtype=float)-float(b) for a, b in e.bounds])))
    prows = np.asarray([product(normals[i], normals[j]) for i, j in ids])
    halves = np.asarray([q for _, _, q in candidates])
    squares, seen = [], set()
    for iteration in range(24):
        if ub < .040000002:
            break
        Y = np.zeros((n, n))
        Y[ii, jj] = res.x[:-1]
        Y[jj, ii] = Y[ii, jj]
        added = 0
        for a, _ in r.negative_cuts(Y):
            key = tuple(map(int, a))
            if key not in seen:
                seen.add(key)
                squares.append(key)
                added += 1
            if added >= 6:
                break
        if not added:
            break
        srows = np.asarray([product(a, a) for a in squares])
        rows = np.vstack((prows, srows))
        model = np.vstack((np.c_[-rows, np.zeros(len(rows))],
                           np.c_[-halves, np.ones(len(halves))]))
        res = c.linprog(np.r_[np.zeros(len(ii)), -1], A_ub=c.csr_matrix(model),
                        b_ub=np.zeros(len(model)),
                        A_eq=[np.r_[np.asarray(product([1]*n, [1]*n)), 0]], b_eq=[1],
                        bounds=[(0, None)]*len(ii)+[(None, None)], method='highs')
        if not res.success:
            raise RuntimeError('square-separated relaxation: '+res.message)
        ub = -res.fun
    if squares:
        print(json.dumps({'phase': 'square_separation', 'squares': len(squares),
                          'initial_bound': old[0], 'final_bound': ub}), flush=True)
    return ub, candidates, ids, res, squares


def exact_sos(e, project):
    ub, candidates, ids, res, squares = project
    norms = [[F(int(x)) for x in row] for row in np.eye(n, dtype=int)] + [
        [F(int(x))-F(b) for x in a] for a, b in e.bounds]
    ds = -res.ineqlin.marginals
    acts = [(int(i), float(ds[i])) for i in np.flatnonzero(ds[:len(ids)] > 1e-9)]
    sacts = [(int(i), float(ds[len(ids)+i])) for i in
             np.flatnonzero(ds[len(ids):len(ids)+len(squares)] > 1e-9)]
    off = len(ids)+len(squares)
    covers = [(int(i), float(ds[off+i])) for i in np.flatnonzero(ds[off:] > 1e-9)]
    coeff = [product(norms[ids[i, 0]], norms[ids[i, 1]]) for i, _ in acts]
    coeff += [[F(x) for x in product(squares[i], squares[i])] for i, _ in sacts]
    coeff += [[c.engine['frac'](x) for x in candidates[i][2]] for i, _ in covers]
    num = [x for _, x in acts+sacts+covers]
    hstart = len(acts)+len(sacts)
    mass = [F(1 if i == j else 2) for i in range(n) for j in range(i, n)]

    def valid(t):
        return (all(x >= 0 for x in t) and sum(t[hstart:]) == 1
                and all(sum(row[k]*x for row, x in zip(coeff, t)) <= m*F(1, 25)
                        for k, m in enumerate(mass)))

    def rounded(den):
        a = [F(x).limit_denominator(den) for x in num]
        scale = sum(a[hstart:])
        return [x/scale for x in a]

    vec = None
    for den in (1000, 100000, 10000000, 1000000000, 1000000000000):
        trial = rounded(den)
        if valid(trial):
            vec = trial
            break
    if vec is None:
        import sympy as sp
        residual = [float(m)/25-sum(float(row[k])*x for row, x in zip(coeff, num))
                    for k, m in enumerate(mass)]
        inds = [k for k, v in enumerate(residual) if abs(v) < 2e-7]
        X = [[coeff[j][k] for j in range(len(coeff))] for k in inds]
        rhs = [mass[k]*F(1, 25) for k in inds]
        X.append([F(j >= hstart) for j in range(len(coeff))])
        rhs.append(F(1))
        reduced, piv = sp.Matrix([row+[v] for row, v in zip(X, rhs)]).rref()
        if len(coeff) in piv:
            return None
        trial = rounded(10000000)
        free = [j for j in range(len(coeff)) if j not in piv]
        for i, j in enumerate(piv):
            trial[j] = F(reduced[i, -1])-sum(F(reduced[i, k])*trial[k] for k in free)
        if not valid(trial):
            return None
        vec = trial
    terms = [[int(ids[i, 0]), int(ids[i, 1]), str(v)]
             for (i, _), v in zip(acts, vec[:len(acts)]) if v]
    sqs = [[list(squares[i]), str(v)] for (i, _), v in
           zip(sacts, vec[len(acts):hstart]) if v]
    halves = []
    eye = np.eye(n, dtype=int)
    for (i, _), v in zip(covers, vec[hstart:]):
        if not v:
            continue
        m, p, _ = candidates[i]
        low, ld = c.safe_lower_bound(e, -c.B[m])
        high, hd = c.safe_lower_bound(e, c.B[m]+eye[p])
        if low < -F(1, 2) or high < F(1, 2):
            return None
        halves.append([m, p, str(v), ld, hd])
    return [terms, halves, sqs]


if __name__ == '__main__':
    c.complete_rlt = sos_rlt
    c.exact_rlt = exact_sos
    c.engine['certificate_tag'] = 'q'
    raise SystemExit(r.main())
