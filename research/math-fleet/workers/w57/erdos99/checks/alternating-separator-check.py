"""Exact abstract regression for w57 alternating terminal separators.
No geometric realization, Lean verification, or optimizer proof is asserted.
"""
import hashlib
import itertools
import json
import random
import sys
from functools import lru_cache
from pathlib import Path

SEED = 570512
rng = random.Random(SEED)
counts = dict(graphs=0, cover_rank_checks=0, separator_checks=0,
              strict_mixed_size_checks=0, source_subset_checks=0,
              frontier_checks=0, global_optimality_compatible_abstract_cases=0,
              bottleneck_cases=0)

def matching_dp(rows, n, q):
    # Each row is the Q-neighbor bitmask of one A vertex. Return exact
    # maximum size and one explicit assignment using subset DP.
    @lru_cache(None)
    def dp(i, avail_a, used_q):
        if i == n:
            return (0, ())
        best, tail = dp(i + 1, avail_a, used_q)
        ans = (best, (-1,) + tail)
        if avail_a >> i & 1:
            for j in range(q):
                if rows[i] >> j & 1 and not used_q >> j & 1:
                    score, tail = dp(i + 1, avail_a, used_q | (1 << j))
                    if score + 1 > ans[0]:
                        ans = (score + 1, (j,) + tail)
        return ans
    return lambda mask: dp(0, mask, 0)

def reach(arcs, sources, deleted):
    reached = sources & ~deleted
    while True:
        new = reached
        for a, out in enumerate(arcs):
            if reached >> a & 1:
                new |= out & ~deleted
        if new == reached:
            return new
        reached = new

def maxflow_paths(arcs, sources, targets):
    # Independent unit-vertex-capacity Edmonds-Karp implementation.
    n = len(arcs)
    source, sink = 2*n, 2*n+1
    cap = [[0]*(2*n+2) for _ in range(2*n+2)]
    for a in range(n):
        cap[2*a][2*a+1] = 1
        if sources >> a & 1:
            cap[source][2*a] = n+1
        if targets >> a & 1:
            cap[2*a+1][sink] = n+1
        for b in range(n):
            if arcs[a] >> b & 1:
                cap[2*a+1][2*b] = n+1
    flow = 0
    while True:
        parent = [-1]*(2*n+2)
        parent[source] = source
        todo = [source]
        for a in todo:
            for b, c in enumerate(cap[a]):
                if c and parent[b] == -1:
                    parent[b] = a
                    todo.append(b)
            if parent[sink] != -1:
                break
        if parent[sink] == -1:
            return flow
        b = sink
        while b != source:
            a = parent[b]
            cap[a][b] -= 1
            cap[b][a] += 1
            b = a
        flow += 1

def check(rows, q, edges):
    n = len(rows)
    full = (1 << n)-1
    dp = matching_dp(rows, n, q)
    nu, matching = dp(full)
    delta = q-nu
    sources = sum(1 << a for a,j in enumerate(matching) if j < 0)
    arcs = [sum(1 << b for b,j in enumerate(matching)
                if b != a and j >= 0 and rows[a] >> j & 1) for a in range(n)]
    assert all(not (r & sources) for r in arcs)
    em = [(1 << a) | (1 << b) for a,b in edges]
    def independent(mask):
        return all(mask & e != e for e in em)
    def tau(mask):
        # Brute cover of induced diameter graph (not matching code).
        induced = [e for e in em if mask & e == e]
        return min(z.bit_count() for z in range(full+1)
                   if z & ~mask == 0 and all(z & e for e in induced))
    # Direct mixed independent-set enumeration: retain A-mask, insert
    # every compatible Q site. Does not use matching or separators.
    best = -1
    for kept in range(full+1):
        if independent(kept):
            conflicts = 0
            for a,r in enumerate(rows):
                if kept >> a & 1:
                    conflicts |= r
            best = max(best, kept.bit_count() + q-conflicts.bit_count())
    # Compare matching rank with disjoint-path max flow for every H.
    rank = []
    for h in range(full+1):
        rho = h.bit_count() + dp(full^h)[0] - nu
        assert rho == maxflow_paths(arcs, sources, h)
        rank.append(rho)
        counts['cover_rank_checks'] += 1
    lam = min(rank[h] for h in range(full+1) if independent(full^h))
    reach_sets = [reach(arcs, sources, z) for z in range(full+1)]
    val = min(z.bit_count()+tau(r) for z,r in enumerate(reach_sets))
    pure = min(z.bit_count() for z,r in enumerate(reach_sets) if independent(r))
    assert lam == val == pure
    assert best == n+delta-lam
    counts['separator_checks'] += len(reach_sets)
    counts['strict_mixed_size_checks'] += 1
    if tau(reach_sets[0]) > delta and lam <= delta:
        counts['bottleneck_cases'] += 1
    if best < n:
        counts['global_optimality_compatible_abstract_cases'] += 1
        assert q < n
        s = n-q
        for ss in range(full+1):
            if ss & ~sources == 0 and ss.bit_count() == s:
                assert not independent(reach(arcs, ss, sources^ss))
                counts['source_subset_checks'] += 1
        for w in range(full+1):
            if independent(w):
                frontier = 0
                for a,out in enumerate(arcs):
                    if w >> a & 1:
                        frontier |= out & ~w
                assert (sources & ~w).bit_count()+frontier.bit_count() >= delta+1
                counts['frontier_checks'] += 1
    counts['graphs'] += 1
    return dict(n=n,q=q,nu=nu,delta=delta,rank_cover=lam,
                best_mixed=best,empty_reachable_cover=tau(reach_sets[0]))

# Separating example in the written note.
fixed = check([1,1,15,2,4,8], 5, [(0,3),(1,4),(2,5)])
assert fixed['delta']==1 and fixed['rank_cover']==1 and fixed['best_mixed']==6
assert fixed['empty_reachable_cover']==3
# Arbitrary abstract graphs (including disconnected graphs and empty Q).
for _ in range(1200):
    n = rng.randrange(2,8)
    q = rng.randrange(0,8)
    p = rng.choice([.15,.35,.65,.9])
    rows = [sum(1<<j for j in range(q) if rng.random()<p) for _ in range(n)]
    d = rng.choice([.15,.35,.7])
    edges = [(a,b) for a,b in itertools.combinations(range(n),2) if rng.random()<d]
    if not edges:
        edges = [(0,1)]
    check(rows,q,edges)
receipt = dict(seed=SEED,python=sys.version.split()[0],command='python /mnt/data/w57-alternating-separator-check.py',
               source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               counts=counts,fixed_example=fixed,exit=0,
               scope='Exact finite abstract graph regressions; no geometric realization or Lean claim.')
Path(__file__).with_suffix('.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
