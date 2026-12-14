"""Search for exact rational sparse-half certificates on an induced Vega16 graph. Requires numpy and scipy. The standard-library leaf verifier provides an independent proof check."""
import numpy as np
from scipy.optimize._highspy._core import _Highs
from fractions import Fraction as F
import json, sys, time
from verify import bits, vega_edges
import argparse
from pathlib import Path
import zlib, base64
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--mask', type=int, required=True)
cli.add_argument('--heavy', required=True, help='Comma-separated original vertex labels; this set must have mass at least one half.')
cli.add_argument('--alpha', type=F, required=True)
cli.add_argument('--order', action='append', default=[], help='Optional inequality i,j imposing w(i) >= w(j). Justify any symmetry from the original theorem separately.')
cli.add_argument('--node-limit', type=int, default=10000)
cli.add_argument('--output', type=Path, required=True)
args = cli.parse_args()
V = list(bits(args.mask))
n = len(V)
edges = vega_edges()
A = np.array([[int(tuple(sorted((i, j))) in edges) for j in V] for i in V])
B = (np.arange(1 << n)[:, None] >> np.arange(n)) % 2
heavy = {int(v) for v in args.heavy.split(',')}
orders = [tuple(map(int, order.split(','))) for order in args.order]
if not heavy.issubset(V) or not all((len(o) == 2 and set(o).issubset(V) for o in orders)):
    cli.error('unknown heavy or ordering vertex')
ind = B[(B * (B @ A)).sum(axis=1) == 0]
all_independent = {sum((int(x) << i for i, x in enumerate(s))) for s in ind}
M = np.array([s for s in ind if all((sum((int(x) << j for j, x in enumerate(s))) | 1 << i not in all_independent for i in range(n) if not s[i]))])
H = np.array([i in heavy for i in V], int)
C = [(s, p) for s in M for p in range(n) if not s[p]]
U = np.array([s + np.eye(n, dtype=int)[p] for s, p in C])
Q = np.array([2 * s - s * A[p] for s, p in C])

class Engine:

    def __init__(self, alpha):
        h = self.h = _Highs()
        h.setOptionValue('output_flag', False)
        h.setOptionValue('threads', 1)
        self.ix = np.arange(n, dtype='int32')
        self.bounds = []
        for i in range(n):
            h.addCol(0, 0, 1000000000.0, 0, [], [])
        h.addRow(1, 1, n, self.ix, np.ones(n))
        for r in M:
            self.add(-r, -alpha)
        self.add(H, 0.5)

    def add(self, a, b):
        self.h.addRow(float(b), 1000000000.0, n, self.ix, np.asarray(a, dtype=float))
        self.bounds.append((a, b))

    def pop(self):
        self.h.deleteRows(1, [self.h.getNumRow() - 1])
        self.bounds.pop()

    def opt(self, a):
        self.h.changeColsCost(n, self.ix, np.asarray(a, dtype=float))
        self.h.run()
        if self.h.modelStatusToString(self.h.getModelStatus()) != 'Optimal':
            return None
        sol = self.h.getSolution()
        return (self.h.getInfo().objective_function_value, np.array(sol.col_value), np.array(sol.row_dual))

def best(l):
    X = B * l
    d = 0.5 - X.sum(axis=1)
    ok = (d[:, None] >= -1e-08) & (d[:, None] <= l[None, :] + 1e-08) & (B == 0)
    N = X @ A
    z = np.where(ok, (X * N).sum(axis=1)[:, None] + 2 * d[:, None] * N, np.inf)
    u, j = np.unravel_index(z.argmin(), z.shape)
    return (z[u, j], u, j)

def frac(x):
    return F(float(x)).limit_denominator(1000000)

def encode(a):
    return [str(frac(x)) for x in a]

def search(alpha, maxnodes=10000, orders=()):
    e = Engine(alpha)
    eye = np.eye(n, dtype=int)
    stats = {'rect': 0, 'pivot': 0, 'nodes': 0, 'deep': 0}

    def lower(a):
        tar = [F(k) for k in a]
        v = e.opt([float(k) for k in tar])
        mu = [frac(k) for k in v[2]]
        assert all((m >= 0 for m in mu[1:]))
        coeff = [mu[0] + sum((q * int(r[i]) for q, (r, _) in zip(mu[1:], e.bounds))) for i in range(n)]
        mu[0] += min([F(0)] + [k - c for k, c in zip(tar, coeff)])
        cert = mu[0] + sum((q * F(b) for q, (_, b) in zip(mu[1:], e.bounds)))
        return (cert, [[i, str(m)] for i, m in enumerate(mu) if m])

    def rec(depth):
        stats['nodes'] += 1
        stats['deep'] = max(depth, stats['deep'])
        if stats['nodes'] > maxnodes or depth > 80:
            raise RuntimeError(str(stats))
        lo = [e.opt(c) for c in eye]
        up = [e.opt(-c) for c in eye]
        l = np.array([v[0] for v in lo])
        hi = -np.array([v[0] for v in up])
        z, mask, p = best(l)
        if z <= 0.04000000001:
            used = [i for i in range(n) if mask >> i & 1 or i == p]
            pr = {i: lower(eye[i]) for i in used}
            t = [pr[i][0] if mask >> i & 1 else F(0) for i in range(n)]
            t[p] = F(1, 2) - sum(t)
            if 0 <= t[p] <= pr[p][0] and sum((t[i] * t[j] * int(A[i, j]) for i in range(n) for j in range(n))) <= F(1, 25):
                stats['rect'] += 1
                return ['w', int(mask), int(p), [[i, pr[i][1]] for i in used]]
        xs = np.array([v[1] for v in lo + up])
        gs = U @ xs.T - 0.5
        qs = Q @ xs.T - 0.6
        mean = xs.mean(axis=0)
        radius = (hi - l) * 0.5
        center = (l + hi) * 0.5
        scaled = B * mean
        adj = scaled @ A
        dw = 0.5 - scaled.sum(axis=1)
        energies = (scaled * adj).sum(axis=1)[:, None] + 2 * dw[:, None] * adj
        sums = B @ xs.T
        feasible = (sums.max(axis=1)[:, None] <= 0.5 + 1e-08) & np.column_stack([np.min(sums + xs[:, j], axis=1) >= 0.5 - 1e-08 for j in range(n)]) & (B == 0)
        rank = np.argwhere(feasible & (energies <= 0.04 + 1e-08))
        if len(rank):
            order = np.argsort(energies[tuple(rank.T)])
            for idx in order[:25]:
                mask, p = rank[idx]
                I = B[mask]
                v = I * A[p]
                Iplus = I + eye[p]
                if -e.opt(-I)[0] > 0.5 + 1e-08 or e.opt(Iplus)[0] < 0.5 - 1e-08:
                    continue
                K = A * I[:, None] * I[None, :] - np.outer(I, v) - np.outer(v, I)
                lin = 2 * K @ center + v
                err = radius @ abs(K) @ radius
                upper = -e.opt(-lin)[0] - center @ K @ center + err
                if upper < 0.04 - 1e-09:
                    li, pli = lower(-I)
                    ui, pui = lower(Iplus)
                    if li < F(-1, 2) or ui < F(1, 2):
                        continue
                    c = [F(0)] * n
                    rad = [F(0)] * n
                    data = []
                    for j in range(n):
                        if I[j]:
                            ljo, pl = lower(eye[j])
                            minus_uj, pu = lower(-eye[j])
                            ujo = -minus_uj
                            c[j] = (ljo + ujo) / 2
                            rad[j] = (ujo - ljo) / 2
                            data.append([j, pl, pu])
                    lin = [F(int(v[i])) + 2 * sum((int(K[i, j]) * c[j] for j in range(n))) for i in range(n)]
                    neg, lp = lower([-q for q in lin])
                    err = sum((abs(int(K[i, j])) * rad[i] * rad[j] for i in range(n) for j in range(n)))
                    shift = sum((int(K[i, j]) * c[i] * c[j] for i in range(n) for j in range(n)))
                    if -neg - shift + err <= F(1, 25):
                        stats.setdefault('affine', 0)
                        stats['affine'] += 1
                        return ['a', int(mask), int(p), pli, pui, data, lp]
        cand = np.flatnonzero((np.min(gs, axis=1) > -1e-08) & (np.min(qs, axis=1) > -1e-08))
        for i in cand:
            if e.opt(U[i])[0] >= 0.5 - 1e-08 and e.opt(Q[i])[0] >= 0.6 - 1e-08:
                su, pu = lower(U[i])
                sq, pq = lower(Q[i])
                if su >= F(1, 2) and sq >= F(3, 5):
                    stats['pivot'] += 1
                    return ['p', int(i), pu, pq]
        ranks = np.array(hi - l)
        j = ranks.argmax()
        mid = frac((l[j] + hi[j]) * 0.5)
        cover = np.mean((gs >= -1e-08) & (qs >= -1e-08), axis=1)
        alt = None
        for i in np.argsort(-cover):
            if cover[i] < 0.35:
                break
            for a, b, other, thr in [(U[i], F(1, 2), Q[i], 0.6), (Q[i], F(3, 5), U[i], 0.5)]:
                if np.min(other @ xs.T) > thr - 1e-08 and e.opt(other)[0] > thr - 1e-08:
                    al = e.opt(a)[0]
                    ah = -e.opt(-a)[0]
                    if al < float(b) - 1e-06 and ah > float(b) + 1e-06:
                        alt = (a, b)
                        break
            if alt:
                break
        a, b = alt if alt is not None else (eye[j], mid)
        del xs, gs, qs, scaled, adj, energies, sums, feasible, rank
        e.add(a, b)
        left = rec(depth + 1)
        e.pop()
        e.add(-a, -b)
        right = rec(depth + 1)
        e.pop()
        return ['b', [int(x) for x in a], str(b), left, right]
    if orders:
        for i, j in orders:
            e.add(eye[V.index(i)] - eye[V.index(j)], F(0))
    start = time.perf_counter()
    try:
        tree = rec(0)
    except Exception as err:
        print('stop', alpha, stats, str(err), flush=True)
        return None
    print('ok', alpha, stats, 'secs', round(time.perf_counter() - start, 2), flush=True)
    return tree
tree = search(args.alpha, args.node_limit, orders)
if tree is None:
    raise SystemExit('Search limit or numerical issue; no certificate produced.')
packet = {'alpha': str(args.alpha), 'orientation': orders, 'tree': tree}
raw = json.dumps(packet, separators=(',', ':')).encode()
args.output.write_bytes(base64.b64encode(zlib.compress(raw, 9)) + b'\n')
