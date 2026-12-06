"""Replay the last 128 exact support/leaf pairs using only Python's standard library.

The input files are the pinned original leaf packets in this directory. Independently
enumerate extreme rays by signed minors and verify every interpolating physical half.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import reduce
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
EDGES = ((0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),
         (2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),
         (8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12))
IV = range(13)

def primitive(v):
    d = reduce(gcd, v, 0) or 1
    return tuple(x//d for x in v)

def dot(v, w):
    return sum(a*b for a, b in zip(v, w))

def det(M):
    if not M:
        return 1
    if len(M) == 1:
        return M[0][0]
    if len(M) == 2:
        return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in M[1:]])
               for j,x in enumerate(M[0]) if x)

def extreme_rays(V, basis, rows):
    free = sorted(set(range(len(V)))-{p for p,_ in basis})
    columns = []
    for index in free:
        v = [int(j == index) for j in range(len(V))]
        for p,b in reversed(basis):
            val = -dot(b,v)
            v = [b[p]*x for x in v]
            v[p] = val
            v = list(primitive(v))
        columns.append(tuple(v[V.index(i)] if i in V else 0 for i in IV))
    dim = len(free)
    if not dim:
        return ()
    normals = {primitive(tuple(dot(c,row) for c in columns)) for row in rows}
    normals.discard((0,)*dim)
    rays = set()
    for facet_rows in combinations(sorted(normals),dim-1):
        dual = tuple((-1)**j*det([r[:j]+r[j+1:] for r in facet_rows]) for j in range(dim))
        if not any(dual):
            continue
        for sign in (1,-1):
            v = tuple(sign*x for x in dual)
            if all(dot(row,v) >= 0 for row in normals):
                physical = primitive(tuple(sum(c[i]*t for c,t in zip(columns,v)) for i in IV))
                assert any(physical) and min(physical) >= 0
                rays.add(physical)
    if any(all(v[j] == 0 for v in rays) for j in V):
        return ()
    return tuple(sorted(rays))

def visit(rows, terms, mask, on_cone):
    V = tuple(i for i in IV if mask>>i & 1)
    vectors = [tuple(r[i] for i in V) for r in rows]
    products = []
    seed = []
    square_rows = []
    for a,b,coefficient in terms:
        assert Fraction(coefficient)>0
        if a == 'square':
            assert all(isinstance(x,int) for x in b)
            square_rows.append(tuple(b[i] for i in V))
        else:
            assert isinstance(a,int) and isinstance(b,int) and 0<=a<len(rows) and 0<=b<len(rows)
            products.append((a,b))
            if a == b and a not in seed:
                seed.append(a)
    for r in square_rows:
        seed.append(len(vectors))
        vectors.append(r)

    def walk(zero):
        basis = []
        def rem(v):
            for p,b in basis:
                t = v[p]
                if t:
                    v = primitive(tuple(x*b[p]-t*y for x,y in zip(v,b)))
            return primitive(v)
        for i in zero:
            r = rem(vectors[i])
            p = next((k for k,x in enumerate(r) if x),None)
            if p is not None:
                basis.append((p, r if r[p]>0 else tuple(-x for x in r)))
                basis.sort()
        def sign(i):
            x = rem(vectors[i])
            if not any(x):
                return 0
            if min(x)>=0:
                return 1
            if max(x)<=0:
                return -1
            return 2
        status = [sign(i) for i in range(len(vectors))]
        if -1 in status[:len(rows)] or any(status[i] in (0,-1) for i in V):
            return
        forced = list(zero)
        ambiguous = None
        for i,j in products:
            if status[i]==0 or status[j]==0:
                continue
            if status[i]==status[j]==1:
                return
            if status[i]==1:
                if j not in forced: forced.append(j)
            elif status[j]==1:
                if i not in forced: forced.append(i)
            elif ambiguous is None:
                ambiguous = (i,j)
        if len(forced)>len(zero):
            walk(forced)
        elif ambiguous is None:
            on_cone(extreme_rays(V,basis,rows))
        else:
            for i in ambiguous:
                walk(zero+[i])
    walk(seed)

def verify_halves(rays, halves, mask):
    y = []
    for v,(m,p) in zip(rays,halves):
        assert 0<=p<13 and 0<=m<8192 and not (m>>p & 1)
        selected = [2*v[i] if m>>i&1 else 0 for i in IV]
        selected[p]=sum(v)-sum(selected)
        assert sum(selected)==sum(v) and all(0<=a<=2*b for a,b in zip(selected,v))
        y.append(selected)
    nonzero = []
    for i in range(len(rays)):
        for j in range(i,len(rays)):
            score=sum(y[i][a]*y[j][b]+y[i][b]*y[j][a] for a,b in EDGES)
            margin=8*sum(rays[i])*sum(rays[j])-50*score
            assert margin>=0
            if margin: nonzero.append((i,j))
    for support in range(1,1<<len(rays)):
        if any(support>>i&1 and support>>j&1 for i,j in nonzero):
            continue
        occupied=sum(1<<k for k in IV if any(support>>i&1 and v[k] for i,v in enumerate(rays)))
        assert occupied & mask != mask

def check():
    data=json.loads((HERE/'physical-interpolants.json').read_text())['cells']
    expected=json.loads((HERE/'remaining-endpoint-branches.json').read_text())
    totals=Counter()
    for c in [0,4,8]:
        raw=(HERE/f'residual-policy-leaves-C{c:02d}.json').read_bytes()
        packet=json.loads(raw)
        assert sha256(raw).hexdigest()==PACKET_SHA256[c]
        assert packet['cell']==c and set(packet['leaves'])==set(expected[str(c)])
        witness=defaultdict(dict)
        provided=set()
        for entry in data[str(c)]:
            k=(entry['path'],entry['mask'])
            sorted_rows=sorted((tuple(v),m,p) for v,m,p in entry['rays'])
            rays=tuple(v for v,_,_ in sorted_rows)
            halves=[(m,p) for _,m,p in sorted_rows]
            verify_halves(rays,halves,k[1])
            witness[k][rays]=halves
            provided.add((k,rays))
        consumed=set()
        for path,leaf in packet['leaves'].items():
            assert leaf['candidateSupports']==expected[str(c)][path]
            assert len(leaf['splitMasks'])==len(path)
            rows=packet['base']+[[((1 if b=='1' else -1)*(2*(m>>j & 1)-1)) for j in IV]
                                  for m,b in zip(leaf['splitMasks'],path)]
            assert rows[:13]==[[int(i==j) for j in IV] for i in IV]
            for mask in leaf['candidateSupports']:
                k=(path,mask)
                def require_witness(rays):
                    totals['subspaces']+=1
                    if not rays:
                        totals['empty_support']+=1
                        return
                    assert rays in witness[k], (c,k,rays)
                    consumed.add((k,rays))
                    totals['interpolants']+=1
                visit(rows,leaf['node']['terms'],mask,require_witness)
                totals['tests']+=1
        assert consumed==provided
    assert totals=={'subspaces':159,'empty_support':15,'interpolants':144,'tests':128},totals
    return dict(totals)

PACKET_SHA256 = {0:'d83b65edd58791d1c81eacb545d9592f0890f509915a530ca226686c4ddce326', 4:'231f37bda250ab73ccb75f29ff4fde3b70594d83cf0d6036bb098e4f8f6f68cc', 8:'c7ecfa6d8e7abbf59f1f4d812cf7cd1517f6d6c05ba93fa1293c998b4b040a4b'}

if __name__=='__main__':
    print(json.dumps(check(),sort_keys=True))
