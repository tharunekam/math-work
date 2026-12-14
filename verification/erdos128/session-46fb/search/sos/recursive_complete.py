"""Exhaustive-half RLT search with rational non-coordinate square splits.

Session sess-20261211-2255-82f0. Builds on attributed original definitions in
complete_candidates.py and uses unchanged verify_rlt.py for final validation.
Numerical search failures are never mathematical counterexamples.
"""
from pathlib import Path
import json
import sys
import time
import os
import traceback
from fractions import Fraction as F
import complete_candidates as c

np, A, B, n, args = c.np, c.A, c.B, c.n, c.args
# Self-contained equivalent of the independent guidance, restricted to small
# integers so exact certificate and downstream Lean expressions stay compact.
from math import gcd
from functools import reduce


def negative_cuts(Y):
    vals, vecs = np.linalg.eigh(Y)
    out = {}
    for val, v in zip(vals, vecs.T):
        if val >= -1e-8:
            continue
        for scale in (1, 2, 3, 4, 6, 8):
            row = np.rint(scale * v / np.max(np.abs(v))).astype(int)
            d = reduce(gcd, map(int, abs(row)), 0)
            if not d:
                continue
            row //= d
            if row[np.flatnonzero(row)[0]] < 0:
                row = -row
            value = float(row @ Y @ row)
            if value < -1e-7:
                out[tuple(row)] = -value / float(row @ row)
    return [(np.asarray(k, dtype=int), F(0)) for k, _ in
            sorted(out.items(), key=lambda kv: (-kv[1], max(abs(x) for x in kv[0])))[:12]]


def priced_capacity_split(e, Y, bound):
    """Expose a cheap lifted half even when it is not cheapest at the mean.

    A missing single capacity is preferred, since one child immediately admits
    that new half. These numerical scores select only an exhaustive halfspace
    split; the final exact verifier still authenticates every closed leaf.
    """
    mean = Y.sum(axis=1)
    sums = B @ mean
    prices = (((B @ (A*Y))*B).sum(axis=1)[:, None]
              - 2*(B*(B @ Y)) @ A + (B*mean) @ A)
    eligible = ((B == 0) & (sums[:, None] <= .5+1e-7)
                & (sums[:, None]+mean[None, :] >= .5-1e-7)
                & (prices < bound-1e-6))
    flat = np.flatnonzero(eligible)
    flat = flat[np.argsort(prices.ravel()[flat])][:160]
    eye = np.eye(n, dtype=int)
    ranges, choices = {}, []
    for k in flat:
        mask, p = np.unravel_index(k, prices.shape)
        missing = []
        impossible = False
        for row, need_upper in ((B[mask], True), (B[mask]+eye[p], False)):
            key = tuple(map(int, row))
            if key not in ranges:
                ranges[key] = (e.opt(row)[0], -e.opt(-row)[0])
            low, high = ranges[key]
            if (need_upper and high <= .5+1e-8) or (not need_upper and low >= .5-1e-8):
                continue
            if not (low < .5-1e-7 and high > .5+1e-7):
                impossible = True
                break
            balance = min(.5-low, high-.5)/(high-low)
            missing.append((balance, row))
        if impossible or not missing:
            continue
        balance, row = max(missing, key=lambda z: z[0])
        choices.append(((len(missing), float(prices[mask, p]), -balance), row))
    if not choices:
        return None
    _, row = min(choices, key=lambda z: z[0])
    return row, F(1, 2)


def main():
    e = c.Engine(args.alpha)
    eye = np.eye(n, dtype=int)
    for u, v in c.engine['orders']:
        e.add(eye[c.engine['V'].index(u)] - eye[c.engine['V'].index(v)], F(0))
    from hashlib import sha256
    domain = {'vertices': list(c.engine['V']),
              'edges': sorted([list(p) for p in c.engine['edges']
                               if p[0] in c.engine['V'] and p[1] in c.engine['V']]),
              'heavy': sorted(c.engine['heavy']), 'alpha': str(args.alpha),
              'orientation': [list(o) for o in c.engine['orders']]}
    source_hashes = {p.name: sha256(p.read_bytes()).hexdigest()
                     for p in [Path(__file__), c.HERE/'recursive_sos.py',
                               c.HERE/'complete_candidates.py', c.INPUTS/'rlt_search.py',
                               c.INPUTS/'verify.py']}
    binding = sha256(json.dumps({'domain': domain, 'sources': source_hashes},
                                sort_keys=True, separators=(',', ':')).encode()).hexdigest()

    stats = {'nodes': 0, 'leaves': 0, 'max_depth': 0, 'square_splits': 0}
    depth_limit = int(os.environ.get('E128_D2_MAX_DEPTH', '40'))
    if not 1 <= depth_limit <= 128:
        raise ValueError('invalid explicit depth limit')
    cache = {}
    for cache_dir in filter(None, os.environ.get('E128_D2_RESUME', '').split(':')):
        for filename in Path(cache_dir).glob('*.json'):
            old = json.loads(filename.read_text())
            if old.get('binding') != binding or old.get('domain') != domain:
                raise ValueError('cached D2 source/domain binding mismatch')
            key = tuple((tuple(a), b) for a, b in old['path'])
            cache[key] = old
    start = time.perf_counter()
    logdir = args.output.parent / (args.output.stem + '-nodes')
    logdir.mkdir(parents=True, exist_ok=True)
    path = []

    def rec(depth):
        stats['nodes'] += 1
        stats['max_depth'] = max(depth, stats['max_depth'])
        if stats['nodes'] > args.node_limit or depth > depth_limit:
            raise RuntimeError('bounded_search_limit')
        old = cache.get(tuple((tuple(a), b) for a, b in path))
        if old is not None:
            if 'tree' in old:
                stats['leaves'] += 1
                return old['tree']
            a = np.asarray(old['split'][0], dtype=int)
            b = F(old['split'][1])
            e.add(a, b)
            path.append([list(map(int, a)), str(b)])
            left = rec(depth+1)
            path.pop()
            e.pop()
            e.add(-a, -b)
            path.append([list(map(int, -a)), str(-b)])
            right = rec(depth+1)
            path.pop()
            e.pop()
            return ['b', list(map(int, a)), str(b), left, right]
        lo = [e.opt(row) for row in eye]
        hi = [e.opt(-row) for row in eye]
        if any(z is None for z in lo + hi):
            raise RuntimeError('infeasible_cell_requires_separate_exact_certificate')
        xs = np.asarray([v[1] for v in lo + hi])
        t = c.complete_rlt(e, xs)
        nodeid = stats['nodes']
        record = {'binding': binding, 'domain': domain, 'sources': source_hashes,
                  'node': nodeid, 'depth': depth, 'alpha': str(args.alpha),
                  'path': path.copy(), 'bound': None if t is None else t[0]}
        if t is not None and t[0] < 0.040000003:
            cert = c.exact_rlt(e, t)
            if cert is not None:
                stats['leaves'] += 1
                record['tree'] = [c.engine.get('certificate_tag', 'r'), cert]
                (logdir / f'leaf-{nodeid:05}.json').write_text(json.dumps(record, separators=(',', ':')))
                print(json.dumps(dict(stats, event='leaf', bound=t[0], elapsed=time.perf_counter()-start)), flush=True)
                return [c.engine.get('certificate_tag', 'r'), cert]
        l = np.asarray([z[0] for z in lo])
        u = -np.asarray([z[0] for z in hi])
        split = None
        if t is not None:
            ii, jj = np.triu_indices(n)
            Y = np.zeros((n, n))
            Y[ii, jj] = t[3].x[:-1]
            Y[jj, ii] = Y[ii, jj]
            record.update(moment=Y.tolist(), adjacency=A.tolist(), target=0.04)
            # Each child facet squared excludes the same indefinite moment.
            for a, b in (negative_cuts(Y) if os.environ.get('E128_D2_SPLIT_MODE', 'capacity-first') == 'square-first' else []):
                low, high = e.opt(a)[0], -e.opt(-a)[0]
                if low < -1e-5 and high > 1e-5 and min(-low, high) > 0.08*(high-low):
                    split = (a, b)
                    stats['square_splits'] += 1
                    break
            if split is None and os.environ.get('E128_D2_SPLIT_MODE') == 'dual-capacity':
                split = priced_capacity_split(e, Y, t[0])
            if split is None:
                mean = Y.sum(axis=1)
                vals = B * mean
                adj = vals @ A
                rem = .5 - vals.sum(axis=1)
                en = np.where((rem[:, None] > -1e-7) & (rem[:, None] < mean[None, :] + 1e-7)
                              & (B == 0), (vals * adj).sum(axis=1)[:, None] + 2*rem[:, None]*adj, np.inf)
                for k in np.argsort(en, axis=None)[:40]:
                    mask, p = np.unravel_index(k, en.shape)
                    for a in (B[mask], B[mask] + eye[p]):
                        low, high = e.opt(a)[0], -e.opt(-a)[0]
                        if low < .5-1e-5 and high > .5+1e-5 and min(.5-low, high-.5) > .08*(high-low):
                            split = a, F(1, 2)
                            break
                    if split is not None:
                        break
            if split is None:
                for a, b in negative_cuts(Y):
                    low, high = e.opt(a)[0], -e.opt(-a)[0]
                    if low < -1e-5 and high > 1e-5 and min(-low, high) > .08*(high-low):
                        split = a, b
                        stats['square_splits'] += 1
                        break
        if split is None and t is None:
            sums = B @ xs.T
            cm = 1-B
            cutloss = ((B @ A)*B).sum(axis=1) + ((cm @ A)*cm).sum(axis=1)
            possible = (sums.min(axis=1) < .5-1e-6) & (sums.max(axis=1) > .5+1e-6) & (B[:, 0] == 0)
            rank = np.flatnonzero(possible)
            if len(rank):
                fraction = np.mean(sums[rank] > .5, axis=1)
                score = cutloss[rank] + 3*np.abs(fraction-.5) + 8*np.abs(sums[rank].mean(axis=1)-.5)
                split = B[rank[np.argmin(score)]], F(1, 2)
        if split is None:
            k = int(np.argmax(u-l))
            split = eye[k], c.engine['frac']((u[k]+l[k])/2)
        a, b = split
        record['split'] = [list(map(int, a)), str(b)]
        (logdir / f'node-{nodeid:05}.json').write_text(json.dumps(record, separators=(',', ':')))
        print(json.dumps(dict(stats, event='split', bound=None if t is None else t[0],
                              normal=list(map(int, a)), threshold=str(b), elapsed=time.perf_counter()-start)), flush=True)
        e.add(a, b)
        path.append([list(map(int, a)), str(b)])
        left = rec(depth+1)
        path.pop()
        e.pop()
        e.add(-a, -b)
        path.append([list(map(int, -a)), str(-b)])
        right = rec(depth+1)
        path.pop()
        e.pop()
        return ['b', list(map(int, a)), str(b), left, right]

    try:
        tree = rec(0)
    except Exception as exc:
        traceback.print_exc()
        result = dict(stats, status='incomplete', error=str(exc), elapsed=time.perf_counter()-start)
        (args.output.parent / (args.output.stem + '-summary.json')).write_text(json.dumps(result, indent=2)+'\n')
        print(json.dumps(result), flush=True)
        return 2
    args.output.write_text(json.dumps({'alpha': str(args.alpha), 'orientation': domain['orientation'], 'tree': tree, 'domain': domain, 'binding': binding}, separators=(',', ':')))
    result = dict(stats, status='exact_candidate', elapsed=time.perf_counter()-start)
    (args.output.parent / (args.output.stem + '-summary.json')).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result), flush=True)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
