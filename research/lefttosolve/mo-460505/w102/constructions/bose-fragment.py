"""Search Bose systems for a 27-point nonvector plane inside a partial translation STS.

The nine quotient points are normalized affine Sidon sets from sidon-nine.json.
The 36 long projective supports in this trial are required to be mutually skew.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import random

ROOT = Path(__file__).parent
rng = random.Random(460505)
ROWS = list(range(9))
EDGES = {pair: n for n, pair in enumerate(combinations(ROWS, 2))}
TRIPLES = {tri: n for n, tri in enumerate(combinations(ROWS, 3))}


def matchings(vertices):
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for j, b in enumerate(vertices[1:], 1):
        for rest in matchings(vertices[1:j] + vertices[j+1:]):
            yield ((a, b),) + rest


OPTIONS = []
for color in ROWS:
    opts = []
    for pairs in matchings([v for v in ROWS if v != color]):
        edges = sum(1 << EDGES[p] for p in pairs)
        triples = sum(1 << TRIPLES[tuple(sorted((*p, color)))] for p in pairs)
        opts.append((edges, triples, pairs))
    OPTIONS.append(opts)


def bose_design(rem, used=0, tris=0):
    if not rem:
        return []
    d = min((len(opts), color, opts) for color in rem
            for opts in [[m for m in OPTIONS[color] if not (m[0] & used or m[1] & tris)]])
    _, color, opts = d
    rng.shuffle(opts)
    for edges, triples, pairs in opts:
        rest = bose_design(rem - {color}, used | edges, tris | triples)
        if rest is not None:
            return [(*p, color) for p in pairs] + rest
    return None


def joins_and_hulls(spec):
    blocks = [tuple(range(3*i, 3*i+3)) for i in ROWS]
    blocks.extend((3*a+t, 3*b+t, 3*c+(t+1)%3) for a,b,c in spec for t in range(3))
    join = [[i for _ in range(27)] for i in range(27)]
    seen = set()
    for tri in blocks:
        for a,b in combinations(sorted(tri), 2):
            assert (a,b) not in seen
            seen.add((a,b))
            c, = set(tri)-{a,b}
            join[a][b] = join[b][a] = c
    assert len(seen) == 351
    hist = Counter()
    # Vertical translation normalizes the first point into phase zero, but
    # checking all 2925 triples also verifies the count independent of normalization.
    for a,b,c in combinations(range(27),3):
        if join[a][b] == c:
            hist[3] += 1
            continue
        xs, visited = [a,b,c], {a,b,c}
        for i, x in enumerate(xs):
            for y in xs[:i]:
                z = join[x][y]
                if z not in visited:
                    visited.add(z); xs.append(z)
        hist[len(xs)] += 1
        if len(xs) != 27:
            return hist
    return hist


def kernel_basis(matrix):
    rows = [row[:] for row in matrix]
    pivots = []
    for col in range(len(rows[0])):
        idx = next((j for j in range(len(pivots),len(rows)) if rows[j][col]),None)
        if idx is None:
            continue
        j = len(pivots)
        rows[idx],rows[j] = rows[j],rows[idx]
        row = rows[j] = [(x * rows[j][col])%3 for x in rows[j]]
        for k in range(len(rows)):
            if k != j:
                rows[k] = [(x-rows[k][col]*v)%3 for x,v in zip(rows[k],row)]
        pivots.append(col)
    basis = []
    for col in range(len(rows[0])):
        if col in pivots:
            continue
        sol = [0]*len(rows[0]); sol[col]=1
        for i,p in enumerate(pivots):
            sol[p]=(-rows[i][col])%3
        basis.append(sol)
    return basis


def sidon_points(code, representative):
    n = code['kernel_dimension']
    cols = [(0,)*n]*representative['zero_columns']
    for v,ct,minus in zip(code['projective_coordinates'],representative['multiplicities'],representative['negative_columns']):
        cols.extend([tuple(v)]*(ct-minus) + [tuple(-x%3 for x in v)]*minus)
    basis=kernel_basis([list(v) for v in zip(*cols[1:])]); dimension=8-n
    assert len(basis)==dimension
    return [(0,)*dimension] + list(zip(*basis))


def direction(v):
    return min(v,tuple(-i%3 for i in v))


def subtract(a,b):
    return tuple((x-y)%3 for x,y in zip(a,b))


def worker():
    code = next(c for c in json.loads((ROOT/'sidon-nine.json').read_text()) if c['affine_dimension']==6)
    candidates=[sidon_points(code,r) for r in code['representatives'] if r['weight_five_pairs']==0]
    for trial in range(100):
        spec = bose_design(set(ROWS))
        assert spec is not None
        hist=joins_and_hulls(spec)
        if hist!={3:117,27:2808}:
            continue
        for attempt in range(100):
            K = rng.choice(candidates)[:]; rng.shuffle(K)
            assert len({direction(subtract(a,b)) for a,b in combinations(K,2)})==36
            hosts=set(); seeds=[]
            for i,j,k in spec:
                tri = (K[i]+(0,), K[j]+(0,), K[k]+(1,))
                group={direction(subtract(a,b)) for a,b in combinations(tri,2)}
                hole=direction(tuple(sum(x)%3 for x in zip(*tri)))
                support=group|{hole}
                assert len(support)==4
                if hosts & support:
                    break
                hosts.update(support)
                seeds.append(tri)
            else:
                return {'ambient':'F3^7','sidon_rows':K,'bose_triples':spec,'plane_point_count':27,
                        'triangle_closure_histogram':dict(hist),'short_direction':[0]*6+[1],
                        'distinct_skew_supports':len(hosts)//4,'long_orbit_seeds':seeds,
                        'trial':trial,'embedding_attempt':attempt}
    raise RuntimeError('no compatible Bose fragment in trial budget')

if __name__=='__main__':
    print(json.dumps(worker(),indent=2))
