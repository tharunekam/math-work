"""Certify ternary cubic upper bounds for every two-special-weight residual."""

import argparse
from collections import Counter
import hashlib
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path


TRIPLES = list(combinations_with_replacement(range(3), 3))
INDEX = {t: i for i, t in enumerate(TRIPLES)}
POINTS = ((2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (0, 1, 1), (1, 0, 1))
CHILDREN = ((0, 3, 5), (3, 1, 4), (5, 4, 2), (3, 4, 5))


def transforms(points, cells):
    """Polarization of a symmetric trilinear form at three midpoint vertices."""
    transforms = []
    for child in cells:
        matrix = []
        for a, b, c in TRIPLES:
            counts = Counter()
            for i, j, k in product(range(3), repeat=3):
                count = points[child[a]][i] * points[child[b]][j] * points[child[c]][k]
                if count:
                    counts[INDEX[tuple(sorted((i, j, k)))]] += count
            matrix.append(tuple(counts.items()))
        transforms.append(tuple(matrix))
    return transforms


TRANSFORMS = transforms(POINTS, CHILDREN)
DIAGONAL = [INDEX[(k,k,k)] for k in range(3)]

def rebase(t, M):
    return tuple(sum(t[k]*weight for k,weight in row) for row in M)


def certificate(tensor, depth_limit, n):
    cells = leaves = depth = 0
    # Include both possible equality rays (x,y,z)=(0,2,1),(2,0,1).
    # Axes X=x/(n-2), Y=y/(n-2), Z=z have been rescaled. The five
    # consecutive boundary points and an interior point triangulate the
    # whole nonnegative cone; these coordinates need not have equal sum.
    D = n-2
    points = ((1,0,0),(0,1,0),(0,2,D),(0,0,1),(2,0,D),(1,1,1))
    initial_cells = tuple((5,i,(i+1)%5) for i in range(5))
    pending = [(rebase(tensor,M),0) for M in transforms(points, initial_cells)]
    while pending:
        t, level = pending.pop()
        cells += 1
        depth = max(depth, level)
        if any(t[i] < 0 for i in DIAGONAL):
            raise ValueError("negative actual cone vertex", level, t)
        if min(t) >= 0:
            leaves += 1
            continue
        if level == depth_limit:
            raise ValueError("depth exhausted", level, t)
        for M in TRANSFORMS:
            child = rebase(t,M)
            pending.append((child, level+1))
    return cells, leaves, depth


def initial(params, n, E, A, p, q):
    da, db, pair, oa, ob, ia, ib, ab, ba = params
    # x and y are the two exceptional vertex weights; z is the common
    # weight of each other vertex. Substitute x=(n-2)X, y=(n-2)Y, z=Z.
    counts = Counter()
    counts[(2,2,2)] += 6*(E-da-db+pair)
    counts[(0,2,2)] += 6*(da-pair)
    counts[(1,2,2)] += 6*(db-pair)
    counts[(0,1,2)] += 6*pair
    counts[(0,0,1)] += 3*ab
    counts[(0,1,1)] += 3*ba
    counts[(0,0,2)] += 3*(oa-ab)
    counts[(1,1,2)] += 3*(ob-ba)
    counts[(0,2,2)] += 3*(ia-ba)
    counts[(1,2,2)] += 3*(ib-ab)
    counts[(2,2,2)] += 3*(A-oa-ob-ia-ib+ab+ba)
    assert sum(counts.values()) == 6*E+3*A
    D = n-2
    # Store six times the polarized tensor, clearing all multinomial denominators.
    return tuple(6*p*D**3 -
        q*counts[t]*D**(3-t.count(2)) * (6//len(set(permutations(t)))) for t in TRIPLES)


def parameters(n, roster_path, rows_path, E, A):
    words = roster_path.read_text().splitlines()
    triples = list(combinations(range(n), 3))
    result = Counter()
    for record in rows_path.read_text().splitlines():
        ix, *rows = map(int, record.split())
        assert len(rows)==n and sum(r.bit_count() for r in rows)==A
        edges = [t for bit,t in zip(words[ix], triples, strict=True) if bit=="1"]
        assert len(edges)==E
        degree = [0]*n
        codegree = [[0]*n for _ in range(n)]
        outgoing = [r.bit_count() for r in rows]
        incoming = [sum(r>>i&1 for r in rows) for i in range(n)]
        for t in edges:
            for i in t:
                degree[i] += 1
            for i,j in combinations(t,2):
                codegree[i][j] += 1
                codegree[j][i] += 1
        def code(a,b):
            return (degree[a],degree[b],codegree[a][b],outgoing[a],outgoing[b],
                    incoming[a],incoming[b],rows[a]>>b&1,rows[b]>>a&1)
        for a,b in combinations(range(n),2):
            result[min(code(a,b),code(b,a))] += 1
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ordinary", type=Path)
    ap.add_argument("orientations", type=Path)
    ap.add_argument("--order", type=int, default=15)
    ap.add_argument("--edges", type=int, default=273)
    ap.add_argument("--arcs", type=int, default=76)
    ap.add_argument("--numerator", type=int, default=5)
    ap.add_argument("--denominator", type=int, default=9)
    args = ap.parse_args()
    params = parameters(args.order,args.ordinary,args.orientations,args.edges,args.arcs)
    records = []
    for key,freq in sorted(params.items()):
        t = initial(key,args.order,args.edges,args.arcs,args.numerator,args.denominator)
        cells,leaves,depth = certificate(t,24,args.order)
        records.append({"parameters":key,"frequency":freq,"tensor":t,"cells":cells,"leaves":leaves,"depth":depth})
    digests={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [args.ordinary,args.orientations]}
    print(json.dumps({"upper":[args.numerator,args.denominator],"input_sha256":digests,
        "cases":sum(params.values()),"distinct_polynomials":len(records),
        "nodes":sum(r["cells"] for r in records),"max_depth":max(r["depth"] for r in records),
        "records":records},separators=(",",":")))


if __name__ == "__main__":
    main()
