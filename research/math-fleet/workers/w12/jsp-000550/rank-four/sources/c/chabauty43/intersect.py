"""Intersect local affine conditions on the two normalized elliptic logarithms."""
import ast
import itertools
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

p = 449
by_direction = defaultdict(lambda: defaultdict(list))
embeddings = []
exact = []
for line in Path(sys.argv[1]).read_text().splitlines():
    if line.startswith("EXACT "):
        exact.append(ast.literal_eval(line[6:]))
    if line.startswith("EMBED "):
        embeddings.append(ast.literal_eval(line[6:]))
    if line.startswith("ROW "):
        i, r, x, y, c, a, b = ast.literal_eval(line[4:])
        by_direction[r][i].append((x, y, c, a, b))
assert len(embeddings) == 6
for i, root, order, lp, lh, eta, cap in embeddings:
    local_points = [row for group in by_direction.values() for row in group.get(i, [])]
    assert len({row[:2] for row in local_points}) == len(local_points) == order
assert any((e[3] * f[4] - e[4] * f[3]) % p
           for e, f in itertools.combinations(embeddings, 2))

def solve(rows):
    c0, a0, b0 = rows[0][2:]
    # Gaussian elimination stores each nonzero pivot with leading coefficient one.
    basis = {}
    for x, y, c, a, b in rows[1:]:
        v = [(a-a0) % p, (b-b0) % p, (c0-c) % p]
        for j in sorted(basis):
            v = [(z-v[j]*w) % p for z, w in zip(v, basis[j])]
        pivot = next((j for j in range(2) if v[j]), None)
        if pivot is None:
            if v[2]:
                return None
            continue
        s = pow(v[pivot], -1, p)
        basis[pivot] = [z*s % p for z in v]
    if len(basis) != 2:
        return [len(basis), None, None]
    n = basis[1][2]
    m = (basis[0][2]-basis[0][1]*n) % p
    return [2, m, n]

survivors=[]
counts=Counter()
for r in sorted(by_direction):
    ds = by_direction[r]
    if len(ds) != 6:
        continue
    counts["common_projective_directions"] += 1
    for points in itertools.product(*(ds[i] for i in range(1, 7))):
        counts["residue_tuples"] += 1
        sol = solve(points)
        if sol is not None:
            counts["tuples_mod_p2"] += 1
            survivors.append(dict(Tmod=r, residue_points=[z[:2] for z in points],
                                  jacobian_rank=sol[0], m=sol[1], n=sol[2]))
# Cover the full projective line and check the four simultaneous branch expansions.
assert [i for i,v in exact] == list(range(1,7))
high=p**4
ramified_dir=92
rho=exact[2][1][1]
assert rho%p == ramified_dir
coefficients={}
for i in (1,3,5,6):
    _,eta,cap,a,b,c,*_ = exact[i-1][1]
    if i==3:
        assert eta == rho
        coefficients[i]=(-1,cap%p)
    else:
        xx=cap*pow(rho-eta,-1,high)%high
        assert (xx**3+a*xx*xx+b*xx+c)%high == 0 and xx%p
        coefficients[i]=(xx%p,-cap*(3*xx*xx+2*a*xx+b)*pow(xx,-2,p)%p)
final=[]
for row in survivors:
    r,m,n = row["Tmod"],row["m"],row["n"]
    points=row["residue_points"]
    assert row["jacobian_rank"]==2
    if r == ramified_dir:
        digs=[]
        for i,(xcenter,k) in coefficients.items():
            assert points[i-1] == (xcenter, -1 if xcenter==-1 else 0)
            lp,lh=embeddings[i-1][3:5]
            digs.append(k*(lp*m+lh*n)**2%p)
        assert len(set(digs))>1
        row["branch_quadratic_digits"]=digs
        continue
    matches=[]
    for label,start,mm,nn in [("P18",6,1,0),("P6",10,-1,2)]:
        for sign in (1,-1):
            if all((v[start]%p,sign*v[start+1]%p)==points[i-1] for i,v in exact):
                assert (sign*mm%p,sign*nn%p)==(m,n)
                matches.append((label,sign))
    assert len(matches)==1
    row["exact_point"],row["sign"]=matches[0]
    final.append(matches[0])
assert set(final)=={("P18",1),("P18",-1),("P6",1),("P6",-1)} and len(final)==4
counts["tuples_after_branch_test"]=len(final)
unit_minor=(embeddings[0][3]*embeddings[1][4]-embeddings[1][3]*embeddings[0][4])%p
assert unit_minor
print(json.dumps(dict(prime=p,log_unit_minor=unit_minor,embeddings=embeddings,
                      counts=dict(counts),branch_coefficients=coefficients,
                      surviving_mod_p2=survivors),indent=2))
