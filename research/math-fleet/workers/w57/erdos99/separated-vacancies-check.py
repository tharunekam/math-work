"""Exact rational missing-edge reconstruction and local stress checks."""
import json, random, sys
import sympy as sp
D=((1,0),(0,1),(-1,1))
N=D+tuple((-i,-j) for i,j in D)
P={(1,0):(2,1),(0,1):(1,2),(-1,1):(-1,1)}
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def norm(a): return max(abs(a[0]),abs(a[1]),abs(a[0]+a[1]))
def ball(r): return [(i,j) for i in range(-r,r+1) for j in range(-r,r+1) if norm((i,j))<=r]
H=[p for p in ball(2) if p!=(0,0)]
def row(x,y):
    d=sub(y,x)
    if d not in P: return row(y,x)
    a,b=P[d]; v=[sp.S(0)]*(2*len(H))
    def accum(p,s):
        if p==(0,0):
            for q in N: accum(q,s/6)
        else:
            k=2*H.index(p);v[k]+=s*a;v[k+1]+=s*b
    accum(x,sp.S(-1));accum(y,sp.S(1));return v
edges=[(x,add(x,d)) for x in H for d in D if add(x,d) in H]
T=sp.Matrix([row(x,y) for x,y in edges]); F=sp.Matrix([row((0,0),d) for d in N]); ids=T.T.rref()[1]; A=T[list(ids),:]; C=A.T.gauss_jordan_solve(F.T)[0].T
assert C*A==F and len(ids)==2*len(H)-3
bound=int(sp.ceiling(sum(c*c for c in C)))
# Exact equilibrium in lattice coordinates: base stress 1 plus one for
# each common vacant neighbor of the two occupied endpoints.
rng=random.Random(57); cases=0; vertices=0; overlaps=0
for sep in (2,3,4):
    for _ in range(120):
        choices=ball(7);rng.shuffle(choices); V=set()
        for p in choices:
            if rng.randrange(3)==0 and all(norm(sub(p,q))>=sep for q in V): V.add(p)
        cases+=1
        for p in ball(9):
            if p in V: continue
            force=[0,0]
            for d in N:
                q=add(p,d)
                if q in V: continue
                w=1+sum(add(p,h) in V and norm(sub(add(p,h),q))==1 for h in N)
                assert 1<=w<=3
                if sep>=3: assert w<=2
                force[0]+=w*d[0];force[1]+=w*d[1]
            assert force==[0,0];vertices+=1
        if sep>=3:
            for p in ball(9):
                for d in D:
                    q=add(p,d)
                    if p in V or q in V: continue
                    k=sum(norm(sub(p,h))<=2 and norm(sub(q,h))<=2 for h in V)
                    assert k<=19;overlaps+=1
out={'python':sys.version.split()[0],'sympy':sp.__version__,'patch_vertices':len(H),'patch_edges':len(edges),'rank':len(ids),'reconstruction_squared_coefficients':str(sum(c*c for c in C)),'patch_constant':bound,'overlap_bound':19,'separated_threshold_denominator':96*(1+19*bound),'stress_cases':cases,'equilibrium_vertices':vertices,'patch_overlap_tests':overlaps,'discrepancies':0}
print(json.dumps(out,indent=2))
