import itertools
import json


def closure(tops):
    return sorted({f for t in tops for k in range(len(t)+1)
                   for f in itertools.combinations(sorted(t), k)}, key=lambda f: (len(f), f))


def det_unit(a):
    a = [list(row) for row in a]
    n = len(a)
    assert all(len(row) == n for row in a)
    sign = 1
    for k in range(n):
        p = next((i for i in range(k, n) if abs(a[i][k]) == 1), None)
        assert p is not None, ('no unit pivot', k, n)
        if p != k:
            a[k], a[p] = a[p], a[k]
            sign = -sign
        z = a[k][k]
        sign *= z
        for i in range(k+1, n):
            q = a[i][k] * z
            if q:
                for j in range(k, n):
                    a[i][j] -= q * a[k][j]
    return sign


def coeff(r, c):
    if len(c) != len(r)+1:
        return 0
    for i in range(len(c)):
        if c[:i]+c[i+1:] == r:
            return (-1)**i
    return 0


# The degree-one capped mapping cylinder from the previous obstruction.
walk = [0,1,2,3,0,1,2,3,0,3,2,1,0]
tops = []
for i, (a,b) in enumerate(zip(walk,walk[1:])):
    u,v = 4+i,4+(i+1)%12
    tops += [(u,v,b),(u,a,b),(16,u,v)]
K = closure(tops)
# A physical spanning tree in the base factor.
parent = list(range(17))
def root(i):
    while parent[i] != i:
        i = parent[i]
    return i
B = {(0,)} | {f for f in K if len(f) == 3}
for f in K:
    if len(f) == 2:
        x,y = map(root,f)
        if x != y:
            parent[x] = y
            B.add(f)
assert len({root(i) for i in range(17)}) == 1
# Second factor has nontrivial first homology (a four-cycle).
W = closure([(17,18),(18,19),(19,20),(17,20)])
J = closure([k+w for k in K if len(k)==3 for w in W if len(w)==2])
S = {k+w for k in B for w in W}
assert S <= set(J)
records = []
for r in range(5):
    rows = [f for f in J if len(f)==r and f not in S]
    cols = [f for f in J if len(f)==r+1 and f in S]
    assert len(rows)==len(cols)
    # Every entry in the complementary projection comes from the base factor.
    for c in cols:
        for i in range(len(c)):
            face=c[:i]+c[i+1:]
            if c[i]>=17:
                assert face in S
    mat = [[coeff(f,c) for c in cols] for f in rows]
    # Order by W-cardinality and W-face, with the same block order on rows/cols.
    order = lambda f: (tuple(x for x in f if x>=17), tuple(x for x in f if x<17))
    rows.sort(key=order); cols.sort(key=order)
    mat = [[coeff(f,c) for c in cols] for f in rows]
    assert all(not mat[i][j] or order(f)[0]==order(c)[0]
               for i,f in enumerate(rows) for j,c in enumerate(cols))
    records.append({'row_cardinality':r,'unit_order':len(rows),
                    'determinant_in_block_order':det_unit(mat)})
# Adjacent-boundary square-zero directly for every actual face.
for c in J:
    if len(c)<2:
        continue
    sums={}
    for i in range(len(c)):
        f=c[:i]+c[i+1:]
        for j in range(len(f)):
            g=f[:j]+f[j+1:]
            sums[g]=sums.get(g,0)+(-1)**(i+j)
    assert all(v==0 for v in sums.values())
assert all(f in S for f in J if len(f)==5)
print(json.dumps({'base_face_counts':[sum(len(f)==r for f in K) for r in range(4)],
                  'join_face_counts':[sum(len(f)==r for f in J) for r in range(6)],
                  'selected_column_counts':[sum(len(f)==r for f in S) for r in range(6)],
                  'projected_unit_minors':records,'boundary_square_zero':True},indent=2))
