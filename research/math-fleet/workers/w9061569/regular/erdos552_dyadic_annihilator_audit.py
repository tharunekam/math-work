"""Exact divided-evaluation Krylov lifting, independent exhaustive controls.
Requires networkx, numpy and sympy. All matrix entries use Python integers.
"""
import itertools as it
import json
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp


def sub(a, b):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for j, x in enumerate(b):
        c[j] -= x
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return tuple(c)


def bitvec(v):
    return sum((int(x) & 1) << j for j, x in enumerate(v))


def powers(A):
    n = len(A)
    out = [np.eye(n, dtype=object)]
    for _ in range(n):
        out.append(out[-1] @ A)
    ix = np.triu_indices(n)
    return [p[ix] for p in out]


def peval(f, P):
    return sum((x * P[i] for i, x in enumerate(f) if x), np.zeros(len(P[0]), dtype=object))


def ladder(P, levels):
    # At level k, basis labels represent polynomials g in J_(k-1),
    # with bit vector g(A)/2^(k-1). Double labels on passage to J_k.
    f = (1,)
    basis = {}
    fs = []
    n = len(P) - 1
    for k in range(levels):
        basis = {i: (v, tuple(2*x for x in g)) for i, (v, g) in basis.items()}
        b = len(f) - 1
        for j in range(n-b+1):
            g = (0,)*j + f
            e = peval(g, P)
            assert all(int(x) % (1 << k) == 0 for x in e)
            v = bitvec(e // (1 << k))
            while v:
                i = v.bit_length() - 1
                if i not in basis:
                    break
                w, h = basis[i]
                v ^= w
                g = sub(g, h)
            if not v:
                assert g[-1] == 1 and len(g)-1 == b+j
                assert all(int(x) % (1 << (k+1)) == 0 for x in peval(g, P))
                f = g
                assert len(basis) == len(f)-1
                fs.append(f)
                break
            basis[i] = (v, g)
        else:
            raise AssertionError('Cayley-Hamilton bound failed')
        for v, g in basis.values():
            assert len(g) < len(f)
            e = peval(g, P)
            assert all(int(x) % (1 << k) == 0 for x in e)
            assert bitvec(e // (1 << k)) == v
    return fs


def brute(P, s, levels):
    # Independent digit-by-digit exhaustive enumeration, no quotient ladder.
    bits = list(it.product(range(2), repeat=s))
    labels = {}
    for b in bits:
        labels.setdefault(bitvec(peval(b, P)), []).append(b)
    cs = [b for b in labels.get(bitvec(P[s]), [])]
    counts = [len(cs)]
    for k in range(1, levels):
        nxt = []
        for c in cs:
            e = peval(c+(1,), P)
            assert all(int(x) % (1 << k) == 0 for x in e)
            for b in labels.get(bitvec(e // (1 << k)), []):
                nxt.append(tuple(x+(1 << k)*y for x,y in zip(c,b)))
        cs = nxt
        counts.append(len(cs))
        if not cs:
            counts.extend([0]*(levels-len(counts)))
            break
        if len(cs)>200000:
            return counts
    return counts


def exact_distinct(A):
    return sp.Matrix(A.tolist()).charpoly().as_poly().sqf_part().degree()


def audit():
    codes = ['Iu?gqWcCg', 'I{c?YGTH_', 'It?iWpACW', 'I{PG`CUAo', 'ItPHOSPDG',
             'J?QIc_qYTH?', 'QIQ?_LLh@?_Ha?s?@OO_[_@Oa?g',
             'RPg?_@@A[CH?BcCPGPCAQTG?CD@G@G']
    graphs = [g for g in nx.graph_atlas_g() if len(g)>=2 and
              all(len(set(g[u])&set(g[v]))<=1 for u,v in it.combinations(g,2))]
    graphs += [nx.from_graph6_bytes(c.encode()) for c in codes]
    graphs += [nx.from_sparse6_bytes(c.encode()) for c in
        [':R__@_bbC`CaD`EdFG_BgHIeFIaCJcE_HMaFMbGOkLNP',
         ':R__@_bbC`CaD`EdFG_BeFIiJaCKgHKL`DKbGaFOkNOP']]
    graphs += [nx.petersen_graph(),nx.cycle_graph(7),nx.complete_bipartite_graph(1,9)]
    counts = Counter()
    strict = []
    witness = None
    for G in graphs:
        A = nx.to_numpy_array(G,dtype=object)
        A = np.array([[int(x) for x in row] for row in A],dtype=object)
        n = len(A)
        d = min(map(int,A.sum(1)))
        assert all((A@A)[i,j]<=1 for i,j in it.combinations(range(n),2))
        P = powers(A)
        fs = ladder(P, 5)
        bs = [len(f)-1 for f in fs]
        s = exact_distinct(A)
        assert bs == sorted(bs) and bs[-1]<=s
        counts['graphs'] += 1
        counts['degree_bounds'] += len(bs)
        counts['exact_at_level_5'] += int(bs[-1]==s)
        counts['strict_4_to_8_degree_growth'] += int(bs[2]>bs[1])
        counts['strict_8_to_16_degree_growth'] += int(bs[3]>bs[2])
        counts['strict_16_to_32_degree_growth'] += int(bs[4]>bs[3])
        # Sextic enumeration only needs n>=6; no massive all-zero matrices.
        if n>=6 and bs[0]>=3:
            bc = brute(P,6,3)
            for j,c in enumerate(bc):
                # Exact count formula: each level's kernel contributes 2^(6-b_i).
                predicted = 0 if bs[j]>6 else 2**sum(6-bs[i] for i in range(j+1))
                assert c==predicted,(n,bs,bc,j,predicted)
                counts['exhaustive_count_checks'] += 1
            if bc[0] and len(bc)>2 and bc[1] and not bc[2]:
                counts['strict_sextic_rejections'] += 1
                code=nx.to_graph6_bytes(G,header=False).decode().strip()
                strict.append(dict(graph6=code,n=n,d=d,bounds=bs,sextic_counts=bc,distinct=s,
                    nearest_band=n in (d*d+d//2,d*d+d//2+1)))
        if nx.to_graph6_bytes(G,header=False).decode().strip()=='Iu?gqWcCg':
            ij=[(0,4),(0,9),(0,0),(5,5)]
            w=[1,5,-3,-5]
            rows=[[int(np.linalg.matrix_power(A,j)[i,k]) for j in range(7)] for i,k in ij]
            combo=[sum(w[t]*rows[t][j] for t in range(4)) for j in range(7)]
            assert all(x%8==0 for x in combo[:6]) and combo[6]%8==4
            assert bs[:3]==[4,5,7] and s==7
            witness=dict(rows=rows,weights=w,combination=combo,degree_bounds=bs,
                         lifts=fs[:3],edges=sorted(map(list,G.edges())))
    assert witness and any(x['nearest_band'] for x in strict)
    return dict(counts=dict(counts),strict_controls=strict,witness=witness,passed=True)


if __name__=='__main__':
    print(json.dumps(audit(),sort_keys=True,indent=2))
