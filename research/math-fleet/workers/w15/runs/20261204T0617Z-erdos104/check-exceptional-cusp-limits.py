"""Exact Q certificates for small-step limits of exceptional cubic grids."""
from itertools import combinations, product
import sympy as S

A = list(range(3, 8))
B = list(range(8, 13))
D = list(range(-13, -18, -1))
N = A + B + D
assert sum(n*n for n in N) == 1780
assert len(set(map(abs, N))) == 15
cells = [(i, 5+j, 10+i+j-2) for i in range(5) for j in range(5)
         if 2 <= i+j <= 6]
assert len(cells) == 19
assert all(sum(N[l] for l in e) == 0 for e in cells)

def det(a, b):
    return a[0]*b[1]-a[1]*b[0]

def verify(name, lines, expected):
    assert all(det(a,b) != 0 for a,b in combinations(lines, 2))
    M = S.zeros(19,30)
    C, alphas = [], []
    for e, labels in enumerate(cells):
        a,b,c = [lines[l] for l in labels]
        assert S.det(S.Matrix.hstack(a,b,c)) == 0
        H = a.cross(b)
        X,Y = -H[0]/H[2],-H[1]/H[2]
        assert all(v[0]*X+v[1]*Y == v[2] for v in (a,b,c))
        C.append((X,Y))
        alpha = [det(b,c),det(c,a),det(a,b)]
        assert all(v != 0 for v in alpha)
        alphas.append(alpha)
        for l,v in zip(labels,alpha):
            M[e,2*l] = v
            M[e,2*l+1] = -v*(-lines[l][1]*X+lines[l][0]*Y)
    assert len(set(C)) == 19
    K = M.T.nullspace()
    assert len(K) == 1 and K[0][-1] != 0
    w = K[0]/K[0][-1]
    assert M.T*w == S.zeros(30,1)
    columns = M.rref()[1]
    assert len(columns) == 18
    # Rank-one limiting metric along the first center coordinate;
    # the dominant normal length is the absolute second normal coordinate.
    f = []
    for l in range(15):
        m = sum(w[e]*alphas[e][labels.index(l)]*C[e][0]**2
                for e,labels in enumerate(cells) if l in labels)
        f.append(S.factor(abs(lines[l][1])*m))
    print(name, 'rank',len(columns),'columns',columns)
    for z in range(0,15,5):
        fs = f[z:z+5]
        zeros = [s for s in product([-1,1],repeat=5)
                 if sum(a*b for a,b in zip(fs,s)) == 0]
        print('family',z//5,'moments',fs,'zero signs',zeros)
        assert zeros == expected

verify('flex cusp', [S.Matrix([1,S.Rational(1,n*n),S.Rational(1,n**3)])
                     for n in N], [])
# Nonflex: two families tend to the metric point O and the third
# to the residual intersection of the tangent at O.  The resulting
# conic-plus-line limit is nondegenerate but the constant signs cancel.
verify('nonflex tangent degeneration',
       [S.Matrix([-n*n,n,1]) for n in A+B] +
       [S.Matrix([n,1,0]) for n in D], [(-1,)*5,(1,)*5])
print('all exact checks passed; SymPy',S.__version__)
