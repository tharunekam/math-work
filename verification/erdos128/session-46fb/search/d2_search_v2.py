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
cli.add_argument('--mask', type=int)
cli.add_argument('--graph', type=Path, help='JSON object with ordered vertices and undirected edges; replaces the built-in Vega16 graph and mask.')
cli.add_argument('--heavy', required=True, help='Comma-separated original vertex labels; this set must have mass at least one half.')
cli.add_argument('--alpha', type=F, required=True)
cli.add_argument('--order', action='append', default=[], help='Optional inequality i,j imposing w(i) >= w(j). Justify any symmetry from the original theorem separately.')
cli.add_argument('--node-limit', type=int, default=10000)
cli.add_argument('--output', type=Path, required=True)
cli.add_argument('--journal', type=Path, required=True, help='Source-bound exact partial-cell checkpoint journal.')
args = cli.parse_args()
if args.graph is not None:
    graph = json.loads(args.graph.read_text())
    V = graph['vertices']
    edges = {tuple(sorted(p)) for p in graph['edges']}
else:
    if args.mask is None:
        cli.error('provide --mask or --graph')
    V = list(bits(args.mask))
    edges = vega_edges()
n = len(V)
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
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from itertools import combinations_with_replacement

def rlt(e, xs, nreturn=100, goal=0.04):
    eye = np.eye(n, dtype=int)
    ones = np.ones(n, dtype=int)
    sums = B @ xs.T
    feasible = (sums.max(axis=1)[:, None] <= 0.5 + 1e-08) & np.column_stack([np.min(sums + xs[:, j], axis=1) >= 0.5 - 1e-08 for j in range(n)]) & (B == 0)
    mean = xs.mean(axis=0)
    X = B * mean
    ad = X @ A
    ener = (X * ad).sum(axis=1)[:, None] + 2 * (0.5 - X.sum(axis=1))[:, None] * ad
    raw = np.argwhere(feasible)
    raw = raw[np.argsort(ener[tuple(raw.T)])]
    candidates = []
    used = {}
    ii, jj = np.triu_indices(n)

    def vector(mat):
        return np.array(mat[ii, jj] + mat[jj, ii] * (ii != jj), float)
    mv = vector(np.ones((n, n)))
    for mask, p in raw:
        if len(candidates) >= nreturn:
            break
        if ener[mask, p] > 0.11:
            break
        for m, ceil in [(mask, True), (mask | 1 << p, False)]:
            if (m, ceil) not in used:
                used[m, ceil] = e.opt(-B[m] if ceil else B[m])[0] >= (-0.5 if ceil else 0.5) - 1e-08
            if not used[m, ceil]:
                break
        else:
            I = B[mask]
            v = I * A[p]
            K = A * I[:, None] * I[None, :] - np.outer(I, v) - np.outer(v, I)
            K2 = K + (v[:, None] + v[None, :]) * 0.5
            candidates.append((int(mask), int(p), vector(K2)))
    if not candidates:
        return None
    normals = np.vstack((eye, np.array([np.asarray(a, dtype=float) - float(b) for a, b in e.bounds])))
    ids = list(combinations_with_replacement(range(len(normals)), 2))
    ids = np.asarray([(i, j) for i, j in ids if j >= n])
    rows = normals[ids[:, 0], :][:, ii] * normals[ids[:, 1], :][:, jj] + normals[ids[:, 0], :][:, jj] * normals[ids[:, 1], :][:, ii] * (ii != jj)
    obj = np.r_[np.zeros(len(ii)), -1]
    product = np.c_[-rows, np.zeros(len(rows))]
    candidate = np.c_[-np.array([q for _, _, q in candidates]), np.ones(len(candidates))]
    model = np.vstack((product, candidate))
    res = linprog(obj, A_ub=csr_matrix(model), b_ub=np.zeros(len(model)), A_eq=[np.r_[mv, 0]], b_eq=[1], bounds=[(0, None)] * len(ii) + [(None, None)], method='highs')
    if not res.success:
        return None
    return (-res.fun, candidates, ids, res)

def lower_bound(e, a):
    a = [F(x) for x in a]
    z = e.opt([float(q) for q in a])
    mul = [frac(q) for q in z[2]]
    normals = [[F(int(v)) for v in r] for r, b in e.bounds]
    slack = [x - mul[0] - sum((m * r[i] for m, r in zip(mul[1:], normals))) for i, x in enumerate(a)]
    mul[0] += min(F(0), min(slack))
    return (mul[0] + sum((m * F(b) for m, (_, b) in zip(mul[1:], e.bounds))), [[i, str(q)] for i, q in enumerate(mul) if q])

def exact_rlt(e, project):
    ub, candidates, ids, res = project
    eye = np.eye(n, dtype=int)
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    norms = [[F(int(x)) for x in r] for r in eye] + [[F(int(x)) - F(b) for x in a] for a, b in e.bounds]
    ds = -res.ineqlin.marginals
    acts = [(int(i), ds[i]) for i in np.flatnonzero(ds[:len(ids)] > 1e-08)]
    covers = [(int(i), ds[len(ids) + i]) for i in np.flatnonzero(ds[len(ids):] > 1e-08)]
    coeff = []
    num = []
    for idx, x in acts:
        r, s = ids[idx]
        a = norms[r]
        b = norms[s]
        coeff.append([a[i] * b[j] + (a[j] * b[i] if i != j else 0) for i, j in pairs])
        num.append(x)
    for idx, x in covers:
        m, p, q = candidates[idx]
        coeff.append([frac(v) for v in q])
        num.append(x)
    mass = [F(1 if i == j else 2) for i, j in pairs]

    def valid(t):
        return all((x >= 0 for x in t)) and sum(t[len(acts):]) == 1 and all((sum((row[k] * x for row, x in zip(coeff, t))) <= m * F(1, 25) for k, m in enumerate(mass)))

    def rounded(den):
        a = [F(float(x)).limit_denominator(den) for x in num]
        scale = sum(a[len(acts):])
        return [x / scale for x in a]
    vec = None
    for den in (1000, 100000, 10000000):
        a = rounded(den)
        if valid(a):
            vec = a
            break
    if vec is None:
        import sympy as sp
        target = [float(m) * 0.04 - sum((float(row[k]) * x for row, x in zip(coeff, num))) for k, m in enumerate(mass)]
        inds = [k for k, t in enumerate(target) if abs(t) < 2e-07]
        X = [[coeff[j][k] for j in range(len(coeff))] for k in inds]
        rhs = [F(1, 25) * mass[k] for k in inds]
        X.append([F(int(j >= len(acts))) for j in range(len(coeff))])
        rhs.append(F(1))
        mat = sp.Matrix([row + [y] for row, y in zip(X, rhs)])
        reduced, piv = mat.rref()
        if len(coeff) in piv:
            return None
        a = rounded(1000000)
        free = [j for j in range(len(coeff)) if j not in piv]
        for i, j in enumerate(piv):
            a[j] = F(reduced[i, -1]) - sum((F(reduced[i, k]) * a[k] for k in free))
        if not valid(a):
            return None
        vec = a
    terms = []
    halves = []
    for (idx, _), v in zip(acts, vec):
        if v:
            terms.append([int(ids[idx, 0]), int(ids[idx, 1]), str(v)])
    for (idx, _), v in zip(covers, vec[len(acts):]):
        if not v:
            continue
        m, p, _ = candidates[idx]
        I = B[m]
        sl, pl = lower_bound(e, -I)
        sh, ph = lower_bound(e, I + eye[p])
        if sl < F(-1, 2) or sh < F(1, 2):
            return None
        halves.append([m, p, str(v), pl, ph])
    return [terms, halves]

# Session sess-20261214-0605-46fb: resumable diagnostics only.
# All certificate inequalities and exact acceptance tests are original.
import hashlib
source_digest = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
cache_header = {'version': 1, 'source_sha256': source_digest, 'vertices': V,
                'edges': sorted([list(p) for p in edges if p[0] in V and p[1] in V]),
                'heavy': sorted(heavy), 'alpha': str(args.alpha), 'orders': [list(o) for o in orders]}
cached_nodes = {}
if args.journal.exists():
    records = [json.loads(line) for line in args.journal.read_text().splitlines() if line]
    if not records or records[0] != {'header': cache_header}:
        raise RuntimeError('Journal input/source binding mismatch')
    for record in records[1:]:
        cached_nodes[record['path']] = record
else:
    args.journal.parent.mkdir(parents=True, exist_ok=True)
    args.journal.write_text(json.dumps({'header': cache_header}, separators=(',', ':')) + '\n')

def bound_key(e):
    return [[list(map(int, a)), str(F(b))] for a,b in e.bounds]

def save_node(e, path, node):
    rec = {'path': path, 'bounds': bound_key(e), 'node': node}
    with args.journal.open('a') as out:
        out.write(json.dumps(rec, separators=(',', ':')) + '\n')
        out.flush()
    cached_nodes[path] = rec

def tree_search(alpha, limit=500, near=True, exact_check=None):
    e = Engine(alpha)
    eye = np.eye(n, dtype=int)
    for u, v in orders:
        e.add(eye[V.index(u)] - eye[V.index(v)], F(0))
    stats = {'nodes': 0, 'leaves': 0, 'depth': 0}
    start = time.perf_counter()

    def rec(depth, path=""):
        stats['nodes'] += 1
        stats['depth'] = max(stats['depth'], depth)
        if stats['nodes'] > limit or depth > 35:
            raise RuntimeError(str(stats))
        prior = cached_nodes.get(path)
        if prior is not None:
            if prior['bounds'] != bound_key(e):
                raise RuntimeError('Journal branch-domain mismatch at ' + path)
            node = prior['node']
            if node[0] == 'r':
                stats['leaves'] += 1
                return node
            cand = np.array(node[1], dtype=int)
            rhs = F(node[2])
            e.add(cand, rhs)
            left = rec(depth + 1, path + '0')
            e.pop()
            e.add(-cand, -rhs)
            right = rec(depth + 1, path + '1')
            e.pop()
            return ['b', list(map(int, cand)), str(rhs), left, right]
        lo = [e.opt(row) for row in eye]
        hi = [e.opt(-row) for row in eye]
        xs = np.array([v[1] for v in lo + hi])
        t = rlt(e, xs, 220)
        if t is not None and t[0] < 0.040000003:
            cert = True if exact_check is None else exact_check(e, t)
            if cert is not None:
                stats['leaves'] += 1
                save_node(e, path, ['r', cert])
                return ['r', cert]
        l = np.array([z[0] for z in lo])
        u = -np.array([z[0] for z in hi])
        if t is None:
            sums=B@xs.T
            cm=1-B
            cutloss=((B@A)*B).sum(axis=1)+((cm@A)*cm).sum(axis=1)
            possible=(sums.min(axis=1)<.5-1e-6)&(sums.max(axis=1)>.5+1e-6)&(B[:,0]==0)
            rank=np.flatnonzero(possible)
            if len(rank):
                fraction=np.mean(sums[rank]>.5,axis=1)
                score=cutloss[rank]+3*np.abs(fraction-.5)+8*np.abs(sums[rank].mean(axis=1)-.5)
                cand=B[rank[np.argmin(score)]]; rhs=F(1,2)
            else:
                cand=eye[np.argmax(u-l)];rhs=frac((max(xs@cand)+min(xs@cand))/2)
        else:
            upper, candidates, ids, z = t
            ii, jj = np.triu_indices(n)
            Y = np.zeros((n, n))
            Y[ii, jj] = z.x[:-1]
            Y[jj, ii] = Y[ii, jj]
            mean = Y.sum(axis=1)
            vals = B * mean
            adj = vals @ A
            rem = 0.5 - vals.sum(axis=1)
            en = np.where((rem[:, None] > -1e-07) & (rem[:, None] < mean[None, :] + 1e-07) & (B == 0), (vals * adj).sum(axis=1)[:, None] + 2 * rem[:, None] * adj, np.inf)
            split = None
            for k in np.argsort(en, axis=None)[:20]:
                mask, p = np.unravel_index(k, en.shape)
                for a in (B[mask], B[mask] + eye[p]):
                    low, high = (e.opt(a)[0], -e.opt(-a)[0])
                    if low < 0.5 - 1e-05 and high > 0.5 + 1e-05 and (0.5 - low > 0.08 * (high - low)) and (high - 0.5 > 0.08 * (high - low)):
                        split = (a, F(1, 2))
                        break
                if split:
                    break
            if split:
                cand, rhs = split
            else:
                vari = np.diag(Y) - mean ** 2
                k = np.argmax(vari)
                cand = eye[k]
                if u[k] - l[k] < 1e-07:
                    k = np.argmax(u - l)
                    cand = eye[k]
                mid = mean[k]
                if min(mid - l[k], u[k] - mid) < 0.1 * (u[k] - l[k]):
                    mid = (u[k] + l[k]) / 2
                rhs = frac(mid)
        if stats['nodes'] % 50 == 1:
            print('trace', stats, 'ub', None if t is None else round(t[0], 7), flush=True)
        save_node(e, path, ['b', list(map(int, cand)), str(rhs)])
        e.add(cand, rhs)
        left = rec(depth + 1, path + '0')
        e.pop()
        e.add(-cand, -rhs)
        right = rec(depth + 1, path + '1')
        e.pop()
        return ['b', list(map(int, cand)), str(rhs), left, right]
    try:
        out = rec(0)
    except Exception as exc:
        print('STOP', stats, str(exc), flush=True)
        return None
    print('DONE', stats, 'seconds', time.perf_counter() - start, flush=True)
    return out
out = tree_search(args.alpha, args.node_limit, exact_check=exact_rlt)
if out is None:
    raise SystemExit('Search stopped without a full certificate.')
packet = {'alpha': str(args.alpha), 'orientation': orders, 'tree': out}
args.output.write_text(json.dumps(packet, separators=(',', ':')))
