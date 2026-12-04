"""Finite independent checks of the center-supported polarity repair theorem."""
import hashlib
import json
import random
from pathlib import Path


def check(q, t, kind):
    assert q > 4*t+5 and t >= 1
    poly = {16: 0b10011, 32: 0b100101, 64: 0b1000011}[q]
    def mul(a, b):
        z = 0
        while b:
            if b & 1:
                z ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return z
    M = [[mul(a,b) for b in range(q)] for a in range(q)]
    points = [(1,y,z) for y in range(q) for z in range(q)] + [(0,1,z) for z in range(q)] + [(0,0,1)]
    n = len(points)
    def form(a, b):
        x,y,z = points[a]; X,Y,Z = points[b]
        return M[x][X] ^ M[y][Z] ^ M[z][Y]
    def bits(mask):
        while mask:
            b = mask & -mask
            yield b.bit_length()-1
            mask ^= b
    lines = [0]*n
    for i in range(n):
        for j in range(i,n):
            if form(i,j) == 0:
                lines[i] |= 1<<j; lines[j] |= 1<<i
    assert all(x.bit_count() == q+1 for x in lines)
    adj = [x & ~(1<<i) for i,x in enumerate(lines)]
    p = points.index((1,1,0)); p0 = points.index((1,0,0))
    D = lines[p] | (1<<p)
    G = ((1<<n)-1) ^ D
    abs_mask = sum(1<<i for i,v in enumerate(points) if v[0] == 0)
    assert (G & abs_mask).bit_count() == q
    assert len({(adj[i]&lines[p]).bit_length() for i in bits(G & abs_mask)}) == q
    rng = random.Random(552*q+t)
    if kind == 'absolute':
        U = rng.sample(list(bits(G & abs_mask)),t)
    elif kind == 'pole':
        U = [p0] + rng.sample(list(bits(G & ~(1<<p0))),t-1)
    else:
        U = rng.sample(list(bits(G)),t)
    W = G ^ sum(1<<i for i in U)
    outside = list(bits(W)); deleted = list(bits(((1<<n)-1)^W))
    threshold = q-t
    neigh = [a&W for a in adj]
    E = [0]*n
    for ix,i in enumerate(outside):
        for j in outside[ix+1:]:
            cn = (neigh[i]&neigh[j]).bit_count()
            assert cn <= 1
            if cn == 0:
                E[i] |= 1<<j; E[j] |= 1<<i
    cliques = 0; calls = 0; maxsize = 0
    # Exact pivoted Bron--Kerbosch with a size-only bound; maximal cliques
    # of size >= threshold cover every eligible neighborhood.
    def visit(R,P,X):
        nonlocal cliques,calls,maxsize
        calls += 1
        if R.bit_count()+P.bit_count() < threshold:
            return
        if not P and not X:
            cliques += 1; maxsize=max(maxsize,R.bit_count())
            assert sum((R&~lines[i])==0 for i in deleted)==1
            return
        pivot=max(bits(P|X),key=lambda i:(P&E[i]).bit_count())
        candidates=P&~E[pivot]
        while candidates:
            v=candidates&-candidates; i=v.bit_length()-1
            visit(R|v,P&E[i],X&E[i]); P^=v; X|=v; candidates^=v
            if R.bit_count()+P.bit_count()<threshold:
                break
    visit(0,W,0)
    assert cliques > 0
    # Test center-edge forcing directly as a matching between line portions.
    eligible=[i for i in deleted if (lines[i]&W).bit_count()>=threshold]
    pairs=0; min_surviving=q+1
    for ia,a in enumerate(eligible):
        X=lines[a]&W
        for b in eligible[ia+1:]:
            if form(a,b)==0:
                continue
            Y=lines[b]&W
            seen=0; count=0
            for v in bits(Y):
                partners=neigh[v]&X
                assert partners.bit_count()<=1 and not (seen&partners)
                seen |= partners; count += partners.bit_count()
            surviving=count-(X.bit_count()-threshold)-(Y.bit_count()-threshold)
            assert surviving>0
            pairs+=1; min_surviving=min(min_surviving,surviving)
    return dict(q=q,t=t,kind=kind,centers=[points[i] for i in U],outside=len(outside),threshold=threshold,large_maximal_cliques=cliques,max_clique=maxsize,search_nodes=calls,eligible_nonadjacent_pole_pairs=pairs,min_guaranteed_matching=min_surviving)


if __name__=='__main__':
    cases=[(16,1,'pole'),(16,2,'absolute'),(16,2,'random'),(32,3,'random'),(32,6,'pole'),(32,6,'absolute'),(32,6,'random')]
    print(json.dumps(dict(source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),cases=[check(*c) for c in cases]),indent=2))
