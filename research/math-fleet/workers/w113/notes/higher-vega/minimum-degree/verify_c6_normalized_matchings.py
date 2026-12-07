"""Exhaust oriented three-phase graphs with normalized pair matchings, at small sizes."""
from collections import Counter, defaultdict
from itertools import permutations, product
from hashlib import sha256
import json

def check_size(n):
    full = (1 << n) - 1
    perms = list(permutations(range(n)))
    subsets = [[s for s in range(1 << n) if s.bit_count() == k] for k in range(n+1)]
    def col_deg(rows):
        return tuple(sum(row >> j & 1 for row in rows) for j in range(n))
    def pm(rows):
        return any(all(row >> j & 1 for row, j in zip(rows, perm)) for perm in perms)
    matrices = {r for r in product(range(1 << n),repeat=n)
                if sum(x.bit_count() for x in r)*2 == n*n and pm(r)}
    by_degrees = defaultdict(list)
    for r in matrices:
        by_degrees[tuple(mask.bit_count() for mask in r)].append(r)
    orbits = dict()
    remaining = matrices.copy()
    while remaining:
        m = min(remaining)
        orbit = set()
        for p in perms:
            renamed = tuple(sum((1 << p[j]) for j in range(n) if row >> j & 1) for row in m)
            for q in perms:
                orbit.add(tuple(renamed[k] for k in q))
        assert orbit <= remaining
        remaining -= orbit
        orbits[m] = len(orbit)

    profiles = Counter()
    cases = 0
    reps = 0
    for a, orbit_size in orbits.items():
        degree_a = tuple(r.bit_count() for r in a)
        need_b = tuple(n-x for x in col_deg(a))
        need_c_columns = tuple(n-x for x in degree_a)
        for b in by_degrees[need_b]:
            degrees = tuple(n-x for x in col_deg(b))
            choices = []
            for j,d in enumerate(degrees):
                allowed = sum(1 << k for k,row in enumerate(a) if all(
                    not(row >> i & 1 and b[i] >> j & 1) for i in range(n)))
                choices.append([s for s in subsets[d] if s & ~allowed == 0])
            for c in product(*choices):
                if c not in matrices or col_deg(c) != need_c_columns:
                    continue
                reps += 1
                cases += orbit_size
                edges = (a,b,c)
                weights = [tuple(row.bit_count() for row in m) for m in edges]
                assert Counter(weights[0]) == Counter(weights[1]) == Counter(weights[2])
                levels = sorted(set(weights[0]))
                sizes = tuple(weights[0].count(k) for k in levels)
                assert sum(sizes) == n
                for i in range(3):
                    for k,row in enumerate(edges[i]):
                        d = weights[i][k]
                        for j in range(n):
                            target = weights[(i+1)%3][j]
                            if target != d:
                                assert bool(row >> j & 1) == (target < d)
                for ix,d in enumerate(levels):
                    size = sizes[ix]
                    assert d*2 == 2*sum(sizes[:ix])+size
                    parts = [[j for j,deg in enumerate(v) if deg == d] for v in weights]
                    # Independently reconstruct the equal neighborhoods twin quotient,
                    # and verify its full adjacency, rather than just comparing densities.
                    twins = []
                    for i,part in enumerate(parts):
                        buckets = defaultdict(set)
                        for v in part:
                            outgoing = tuple(w for w in parts[(i+1)%3] if edges[i][v] >> w & 1)
                            incoming = tuple(w for w in parts[(i-1)%3] if edges[(i-1)%3][w] >> v & 1)
                            buckets[outgoing,incoming].add(v)
                        assert len(buckets)==2 and all(len(t)*2==size for t in buckets.values())
                        twins.append(list(buckets.values()))
                    adj = [set() for _ in range(6)]
                    for i in range(3):
                        for p,c1 in enumerate(twins[i]):
                            for q,c2 in enumerate(twins[(i+1)%3]):
                                statuses = {bool(edges[i][x] >> y & 1) for x in c1 for y in c2}
                                assert len(statuses)==1
                                if True in statuses:
                                    v,w=2*i+p,2*((i+1)%3)+q
                                    adj[v].add(w)
                                    adj[w].add(v)
                    assert all(len(neighbors)==2 for neighbors in adj)
                    reachable={0}
                    for _ in range(6):
                        reachable |= set().union(*(adj[v] for v in reachable))
                    assert len(reachable)==6
                profiles['+'.join(map(str,sizes))] += orbit_size
    return dict(phase_size=n,half_density_matching_matrices=len(matrices),first_pair_orbits=len(orbits),
                labeled_triples=cases,first_pair_reduced_triples=reps,ordered_level_sizes=dict(sorted(profiles.items())))

if __name__ == '__main__':
    rows=[check_size(n) for n in [2,4]]
    print(json.dumps(rows,indent=2))
