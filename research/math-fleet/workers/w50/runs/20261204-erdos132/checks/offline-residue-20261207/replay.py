from collections import Counter
from itertools import combinations, product
import json

# Every subset with 2..8 sites of the 4x4 integral grid, and several primes.
# For mod 3 and mod 7 the zero-residue class equals the same-cell edge set.
points = list(product(range(4), repeat=2))
counts = Counter()
for n in range(2,9):
    for s in combinations(points,n):
        ds = Counter((a-c)**2+(b-d)**2 for (a,b),(c,d) in combinations(s,2))
        counts['configurations'] += 1
        rare = {v for v,m in ds.items() if m<=n}
        for p in (3,5,7,11):
            mass=Counter()
            for v,m in ds.items(): mass[v%p]+=m
            light={r for r,m in mass.items() if 0<m<=n}
            assert all(v in rare for v in ds if v%p in light)
            assert len(light)<=len(rare)
            counts['residue_fiber_checks'] += len(mass)
            if p%4==3:
                cells=Counter((x%p,y%p) for x,y in s)
                assert mass[0]==sum(k*(k-1)//2 for k in cells.values())
                counts['anisotropic_cluster_checks'] += 1
                if 0<mass[0]<=n: counts['light_nonempty_zero_fibers']+=1
print(json.dumps(dict(counts),sort_keys=True,indent=2))

# p-adic layer replay, with exact integer coordinates and no floating point.
from random import Random
rng = Random(132)
def val(x,p):
    assert x>0
    v=0
    while x%p==0: x//=p; v+=1
    return v
vc=Counter()
for trial in range(20000):
    n=rng.randrange(2,25)
    s=set()
    while len(s)<n:
        k=rng.randrange(0,6)
        s.add((3**k*rng.randrange(-10,11),3**k*rng.randrange(-10,11)))
    s=list(s)
    ds=Counter((a-c)**2+(b-d)**2 for (a,b),(c,d) in combinations(s,2))
    for p in (3,7,11):
        layers=Counter()
        for d,m in ds.items():
            v=val(d,p)
            assert v%2==0
            layers[v//2]+=m
        maxj=max(layers)+1
        C=[]
        for j in range(maxj+1):
            cells=Counter((a%(p**j),b%(p**j)) for a,b in s)
            C.append(sum(k*(k-1)//2 for k in cells.values()))
        for j in range(maxj):
            assert C[j]-C[j+1]==layers[j]
            vc['layer_identities']+=1
        rare={d for d,m in ds.items() if m<=n}
        light={j for j,m in layers.items() if 0<m<=n}
        assert len(light)<=len(rare)
        assert all(d in rare for d in ds if val(d,p)//2 in light)
        vc['config_prime_checks']+=1
        vc['light_layers']+=len(light)
print(json.dumps(dict(vc),sort_keys=True,indent=2))
