"""Independent integer-only sanity checks for CRTMaskCodeConcentration.md."""
from itertools import product, combinations
from random import Random
from math import prod, comb

rng = Random(41)
checks = [0, 0, 0, 0, 0]
for dims in [(2,2),(2,3),(3,3),(2,2,2),(2,3,3),(2,2,2,2),(3,2,2,2)]:
    pts = list(product(*(range(r) for r in dims)))
    R, k = len(pts), len(dims)
    for run in range(12):
        w = [rng.randrange(8) for _ in pts]
        W = sum(w)
        if not W:
            continue
        hist = [0] * (1 << k)
        u = 0
        for a,b,c in product(range(R), repeat=3):
            x,y,z = pts[a],pts[b],pts[c]
            if not all(zz==xx or zz==yy for xx,yy,zz in zip(x,y,z)):
                continue
            wt = w[a]*w[b]*w[c]
            u += wt
            for mask in range(1 << k):
                if all(z[i]==(x[i] if mask>>i&1 else y[i]) for i in range(k)):
                    hist[mask] += wt
        for h in hist:
            assert h*R >= W**3
            checks[0] += 1
        Bnum, Bden = R*u, W**3
        assert Bnum >= Bden
        checks[1] += 1
        v = [a if a*R*Bden <= 2*Bnum*W else 0 for a in w]
        V = sum(v)
        assert 2*V >= W
        assert max(v)*R*Bden <= 4*Bnum*V
        checks[2] += 1
        # Compute the actual weighted intersection, not the uniform bound.
        for s,t in combinations(range(1 << k), 2):
            n = 0
            for x,y in product(range(R), repeat=2):
                if any((s^t)>>i&1 and pts[x][i]!=pts[y][i] for i in range(k)):
                    continue
                z = tuple(pts[x][i] if s>>i&1 else pts[y][i] for i in range(k))
                n += v[x]*v[y]*v[pts.index(z)]
            rdel = prod(dims[i] for i in range(k) if (s^t)>>i&1)
            assert n*R*rdel*Bden**3 <= 64*Bnum**3*V**3
            checks[3] += 1
for k in range(1,257):
    L, d = 2**(k//16), k//4+1
    assert L*sum(comb(k,i) for i in range(d)) <= 2**k
    assert L**4 <= 2**d
    checks[4] += 1
print(dict(zip(['mask_lower','diagonal','truncation','intersection','code_bound'],checks)))
