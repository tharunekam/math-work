"""Test the characteristic coefficient identities on four-dimensional coordinate cubics."""
from itertools import combinations_with_replacement
from fractions import Fraction
import json


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def linear(*terms):
    return [sum(k*v[i] for k, v in terms) for i in range(len(terms[0][1]))]


def product(triple, v, w):
    return [sum(v[j]*w[k] for j in range(4) for k in range(4)
                if tuple(sorted((i,j,k))) == triple) for i in range(4)]


def equation(c, d, s, v):
    h = [s, *v]
    k, u = product(c, h, h), product(d, h, h)
    return linear((2*s, product(c, h, u)), (5*k[0], u), (-4*s, product(d, h, k)))


def coefficients(evaluations):
    """Recover an exact degree-four vector polynomial by interpolation."""
    result = [[Fraction(0)]*4 for degree in range(5)]
    for k, vector in enumerate(evaluations):
        p = [Fraction(1)]
        for t in range(5):
            if k == t:
                continue
            q = [Fraction(0)] * (len(p)+1)
            for i, x in enumerate(p):
                q[i] -= t*x/(k-t)
                q[i+1] += x/(k-t)
            p = q
        for degree, value in enumerate(p):
            result[degree] = linear((1,result[degree]),(value,vector))
    return result


v = [2,-3,5]
e = [1,0,0,0]
w = [0,*v]
triples = list(combinations_with_replacement(range(4),3))
for c in triples:
    a, *b = product(c,e,e)
    qv = product(c,w,w)[0]
    tvv = product(c,w,w)[1:]
    for d in triples:
        u = coefficients([equation(c,d,s,v) for s in range(5)])
        alpha, *beta = product(d,e,e)
        bv, betav = dot(b,v), dot(beta,v)
        if c.count(0) == 1:
            if d.count(0) >= 2:
                assert u[1][0] == 6*qv*betav
                if not any(beta):
                    assert u[2][0] == alpha*qv
            continue
        def h(z):
            return product(d,e,[0,*z])[1:]
        def t(z, y):
            return product(c,[0,*z],[0,*y])[1:]
        def f(z, y):
            return product(d,[0,*z],[0,*y])[1:]
        assert u[4][0] == 3*a*alpha-2*dot(b,beta)
        assert u[3][0] == 10*a*betav+4*alpha*bv
        assert u[4][1:] == linear((2*alpha,b),(a,beta),(-4,h(b)))
        assert u[3][1:] == linear((4*betav,b),(2*bv,beta),(2,t(v,beta)),
                                   (6*a,h(v)),(-4,f(v,b)))
        if alpha == 0 and not any(beta):
            assert u[2][0] == 7*a*dot(v,h(v))+2*dot(b,f(v,v))
            assert u[2][1:] == linear((2*dot(v,h(v)),b),(4,t(v,h(v))),
                                       (5*a,f(v,v)),(12*bv,h(v)),(-4,h(tvv)))
            if d.count(0) == 0:
                assert u[1][1:] == linear((2,t(v,f(v,v))),(10*bv,f(v,v)),(-4,f(v,tvv)))
print(json.dumps({'ambient_dimension':4,'symmetric_cubic_basis_size':len(triples),
                  'coefficient_basis_pairs':len(triples)**2,
                  'v':v,'all_rows':'verified'},indent=2))
