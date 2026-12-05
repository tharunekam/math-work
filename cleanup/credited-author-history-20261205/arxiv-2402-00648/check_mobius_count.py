"""Exact, finite sample replay of the Möbius critical equation over Q, using SymPy."""
import json
import random
from sympy import Poly, QQ, symbols


def check(n):
    t = symbols('t')
    rng = random.Random(1401648 + n)
    x = sorted(rng.sample(range(-4*n, 4*n+1), n))
    y = rng.sample(range(-6*n, 6*n+1), n)
    linear = [Poly(t-xi,t,domain=QQ) for xi in x]
    one = Poly(1,t,domain=QQ)
    nodes = one
    for factor in linear: nodes *= factor
    omitted = [nodes.exquo(factor) for factor in linear]
    num = sum((n*yi-sum(y))*pi for yi,pi in zip(y,omitted))
    gram = n*sum(pi*pi for pi in omitted)-sum(omitted)**2
    critical = 2*num.diff()*gram-num*gram.diff()
    checks = {name:int(critical.gcd(other).degree()) for name,other in
              [('derivative',critical.diff()),('numerator',num),('gram',gram),('input_nodes',nodes)]}
    assert critical.degree()==3*n-8 and not any(checks.values())
    # The residual of an affine least-squares fit is orthogonal to 1,x.
    # Orthogonality to x² would create an affine critical transformation.
    sx,sxx,sxxx = (sum(xi**k for xi in x) for k in (1,2,3))
    sy,sxy,sxxy = (sum(xi**k*yi for xi,yi in zip(x,y)) for k in (0,1,2))
    det = n*sxx-sx*sx
    assert det>0
    a,b = sxx*sy-sx*sxy, n*sxy-sx*sy
    obstruction = a*sxx+b*sxxx-det*sxxy
    assert obstruction != 0
    return {'n':n,'x':x,'y':y,'critical_degree':int(critical.degree()),'gcd_degrees':checks,
            'affine_obstruction':int(obstruction)}

if __name__=='__main__':
    print(json.dumps([check(n) for n in range(4,15)],indent=2))
