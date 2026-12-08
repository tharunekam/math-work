from itertools import combinations
from math import comb
import json

# Cardinality grading includes the empty face (augmentation).
def faces(V, r):
    return set(combinations(V, r))
def cone_board(V, apex, n):
    return set().union(*(faces(V,r) for r in range(n+1)),
                       {s for s in faces(V,n+1) if apex in s})
def bd(s):
    return {s[:i]+s[i+1:]: (-1)**i for i in range(len(s))}
def unit_rank(rows, cols):
    a = [[bd(c).get(r,0) for c in cols] for r in rows]
    nr, nc = len(rows), len(cols)
    k = 0
    while k < min(nr,nc):
        hit = next(((i,j) for i in range(k,nr) for j in range(k,nc)
                    if abs(a[i][j]) == 1), None)
        if hit is None:
            assert all(a[i][j] == 0 for i in range(k,nr) for j in range(k,nc))
            break
        i,j = hit
        a[k],a[i] = a[i],a[k]
        for row in a:
            row[k],row[j] = row[j],row[k]
        p = a[k][k]
        for i in range(k+1,nr):
            q = a[i][k]*p
            for j in range(k,nc):
                a[i][j] -= q*a[k][j]
        k += 1
    return k

def audit(X,n):
    chain = [sorted(s for s in X if len(s)==r) for r in range(n+2)]
    for s in X:
        for t in bd(s):
            assert t in X
        b = {}
        for t,a in bd(s).items():
            for u,c in bd(t).items():
                b[u] = b.get(u,0)+a*c
        assert all(v==0 for v in b.values())
    ranks = [0]+[unit_rank(chain[r-1],chain[r]) for r in range(1,n+2)]+[0]
    assert all(len(chain[r])==ranks[r]+ranks[r+1] for r in range(n+2))
    return {'face_counts':list(map(len,chain)), 'boundary_ranks':ranks[1:-1]}

n=3
I={0,1,2}; L=I|{3,4}; R=I|{5,6}; V=L|R; apex=0
A=cone_board(sorted(L),1,n); B=cone_board(sorted(R),2,n)
C=A|B
assert A&B==set().union(*(faces(sorted(I),r) for r in range(len(I)+1)))
mixed=lambda s: bool(set(s)&(L-I)) and bool(set(s)&(R-I))
M=set().union(*({s for s in faces(sorted(V),r) if mixed(s)} for r in range(n+1)))
T={tuple(sorted(s+(apex,))) for s in M if len(s)==n and apex not in s}
Y=C|M|T
assert all(faces(sorted(V),r)<=Y for r in range(n+1))
assert max(map(len,Y))==n+1
new=Y-C
assert all(mixed(s) for s in new)
# Exact relative cone contraction on each physical new face.
for s in new:
    def h(t):
        if t not in new or apex in t: return {}
        u=tuple(sorted(t+(apex,)))
        assert u in new
        return {u:(-1)**u.index(apex)}
    z={}
    for t,a in h(s).items():
        for u,c in bd(t).items():
            if u in new: z[u]=z.get(u,0)+a*c
    for t,a in bd(s).items():
        for u,c in h(t).items(): z[u]=z.get(u,0)+a*c
    assert {u:a for u,a in z.items() if a}=={s:1}
print(json.dumps({'left':audit(A,n),'right':audit(B,n),'intersection':audit(A&B,n),
                  'union':audit(C,n),'extension':audit(Y,n),'mixed_faces':len(new),
                  'new_top_faces':len(T),'relative_contraction_identities':len(new)},indent=2))
