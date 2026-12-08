"""Enumerate labelled C4-free hosts, testing the leave-component variance bound exactly."""
from collections import Counter
from itertools import combinations
from fractions import Fraction
import json


def audit(n):
    edges = list(combinations(range(n), 2))
    rows = [0] * n
    stats = Counter()
    examples = {}
    def visit(i):
        if i < len(edges):
            a, b = edges[i]
            visit(i+1)
            # A new four-cycle uses a three-edge path from a to b in the old graph.
            if any(rows[v] & rows[b] for v in range(n) if rows[a] >> v & 1):
                return
            rows[a] ^= 1 << b
            rows[b] ^= 1 << a
            visit(i+1)
            rows[a] ^= 1 << b
            rows[b] ^= 1 << a
            return
        g = [row.bit_count() for row in rows]
        d = min(g)
        if d < 2:
            return
        stats['hosts'] += 1
        leaves = [sum(1 << j for j in range(n) if j != v and not row & rows[j]) for v, row in enumerate(rows)]
        u = [g[v] - 1 - leaves[v].bit_count() for v in range(n)]
        remaining = (1 << n) - 1
        comps = []
        while remaining:
            new = remaining & -remaining
            comp = 0
            while new:
                comp |= new
                reached = 0
                for v in range(n):
                    if (new >> v) & 1:
                        reached |= leaves[v]
                new = reached & ~comp
            remaining ^= comp
            comps.append(comp)
        heavy = [c for c in comps if sum(u[v] for v in range(n) if c >> v & 1) < 0]
        assert len(heavy) <= 1
        if sum(u) < 0:
            assert heavy
            stats['heavy_total_hosts'] += 1
            if len(comps) > 1:
                h = heavy[0]
                stats['heavy_total_disconnected'] += 1
                examples.setdefault('heavy_total_disconnected', [n, list(rows),u,comps])
        if len(comps) > 1:
            stats['disconnected'] += 1
        k = n - 2 - d * (d - 2)
        for mask in range(1, (1 << len(comps))-1):
            S = sum(c for j,c in enumerate(comps) if mask >> j & 1)
            s = S.bit_count()
            x = [n-s if S >> v & 1 else -s for v in range(n)]
            ax = [sum(x[w] for w in range(n) if rows[v] >> w & 1) for v in range(n)]
            y = [u[v]*x[v] for v in range(n)]
            assert y == [sum(ax[w] for w in range(n) if rows[v] >> w & 1) for v in range(n)]
            energy = sum(u[v]*x[v]**2 for v in range(n))
            assert energy == sum(t*t for t in ax)
            lhs = n*sum(v*v for v in y) - sum(y)**2
            rhs = k*n*energy
            assert lhs <= rhs
            stats['cuts'] += 1
            if lhs == rhs:
                stats['equality_cuts'] += 1
            if len(set(u))>1 and len(comps)>1:
                examples.setdefault('irregular_cut',[n,list(rows),u,comps,lhs,rhs])
    visit(0)
    return dict(stats), examples


if __name__ == '__main__':
    import sys
    upper = int(sys.argv[1]) if len(sys.argv)>1 else 6
    for n in range(3,upper+1):
        s,e=audit(n)
        print(json.dumps(dict(n=n,counts=s,examples=e)),flush=True)
