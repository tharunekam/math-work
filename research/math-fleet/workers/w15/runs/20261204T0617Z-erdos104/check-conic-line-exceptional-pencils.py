"""Exact rational metric witnesses for the two circular conic-plus-line exceptions."""
from itertools import combinations, product
from math import gcd
import sympy as s


def unit(t):
    return s.Rational(1-t*t,1+t*t), s.Rational(2*t,1+t*t)


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def check(offset):
    step, first, second = map(unit, (3,5,11))
    powers = [(1,0)]
    for _ in range(6):
        powers.append(mul(powers[-1],step))
    u = [mul(first,z) for z in powers[:5]] + [mul(second,z) for z in powers[:5]]
    d = [mul(mul(first,second),z) for z in powers[2:7]]
    pts = [(offset+mul(z,z)[0],mul(z,z)[1],s.Integer(1)) for z in u]
    pts.extend((-z[1],z[0],s.Integer(0)) for z in d)
    lengths = ([s.Integer(1)]*10 if offset == 0 else [2*z[0] for z in u]) + [s.Integer(1)]*5
    assert all(l*l == p[0]*p[0]+p[1]*p[1] and l for p,l in zip(pts,lengths))
    assert all(det(a,b) for a,b in combinations(pts,2))
    cells = [(i,j) for i in range(5) for j in range(5) if 2 <= i+j <= 6]
    matrix = s.zeros(19, 30)
    centers, cofs = [], []
    for line, (i,j) in enumerate(cells):
        ids = [i,5+j,8+i+j]
        a,b,dpoint = [pts[k] for k in ids]
        x = (a[2]*b[1]-b[2]*a[1])/det(a,b)
        y = (a[0]*b[2]-b[0]*a[2])/det(a,b)
        assert dpoint[0]*x+dpoint[1]*y == dpoint[2]
        alpha = [det(b,dpoint),det(dpoint,a),det(a,b)]
        for k,h in zip(ids,alpha):
            nx,ny,_ = pts[k]
            matrix[line,2*k] = h
            matrix[line,2*k+1] = -h*(-ny*x+nx*y)
        centers.append((x,y)); cofs.append((ids,alpha))
    assert len(set(centers)) == 19
    kernel = matrix.transpose().nullspace()
    assert len(kernel)==1 and kernel[0][cells.index((4,2))] != 0
    assert matrix.transpose()*kernel[0] == s.zeros(30,1)
    f = [s.Integer(0)]*15
    for e,((x,y),(ids,alpha)) in enumerate(zip(centers,cofs)):
        for k,h in zip(ids,alpha):
            f[k] += kernel[0][e]*h*(x*x+y*y)*lengths[k]
    den = s.ilcm(*(int(q.q) for q in f))
    fv = [int(den*q) for q in f]
    common = gcd(*fv)
    fv = [q//common for q in fv]
    minimum = min(abs(fv[0] + sum(a*b for a,b in zip(word,fv[1:])))
                  for word in product((1,-1),repeat=14))
    assert minimum > 0
    print(f'offset {offset}: distinct 15 normal directions, 19 finite distinct concurrent '
          f'centers, exact rank 18, omitted coefficient nonzero; all 16384 signed sums nonzero.')
    print(f'Minimum absolute signed sum in the primitive integer normalization: {minimum}')


if __name__ == '__main__':
    check(0)
    check(1)
