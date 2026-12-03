"""Exact exploratory search for quadratic O(n)-equivariant Killing covariants.

This is a finite rational linear-algebra test, not a proof of rigidity.
"""
import itertools
import json
import random
import sys
from pathlib import Path

import sympy as sp


def sample(n, rng):
    h = sp.Matrix(sp.symbols(f'h0:{n}'))
    triples = list(itertools.combinations_with_replacement(range(n), 3))
    cv = {t: rng.randint(-3, 3) for t in triples}
    bv = [{t: rng.randint(-3, 3) for t in triples} for _ in range(n)]
    c = lambda i,j,k: cv[tuple(sorted((i,j,k)))]
    b = lambda a,i,j,k: bv[a][tuple(sorted((i,j,k)))]
    def C(v,w):
        return sp.Matrix([sum(c(i,j,k)*v[j]*w[k] for j in range(n) for k in range(n)) for i in range(n)])
    def B(x,v,w):
        return sp.Matrix([sum(b(a,i,j,k)*x[a]*v[j]*w[k] for a in range(n) for j in range(n) for k in range(n)) for i in range(n)])
    k = C(h,h)
    r = B(h,h,h)
    e = (2*C(h,r)+5*B(k,h,h)-4*B(h,h,k)).applyfunc(sp.expand)
    lap = lambda f: sp.expand(sum(sp.diff(f,x,2) for x in h))
    div = sp.expand(sum(sp.diff(e[i],h[i]) for i in range(n)))
    he_lap = sp.expand(sum(h[i]*lap(e[i]) for i in range(n)))
    hh = h.dot(h)
    contractions = [div, he_lap, sp.expand(hh*lap(div)), sp.expand(hh*sum(h[i]*lap(lap(e[i])) for i in range(n)))]
    tau = sp.Matrix([sum(c(i,j,j) for j in range(n)) for i in range(n)])
    dtau = sp.Matrix([sum(b(a,i,j,j)*h[a] for a in range(n) for j in range(n)) for i in range(n)])
    covariants = [
        2*sum(c(i,a,b_)*b(x,j,a,b_)*h[i]*h[j]*h[x] for i in range(n) for j in range(n) for a in range(n) for b_ in range(n) for x in range(n)),
        B(h,h,h).dot(tau)+C(h,h).dot(dtau),
        2*tau.dot(h)*dtau.dot(h),
        2*hh*sum(c(i,j,k_)*b(x,i,j,k_)*h[x] for x in range(n) for i in range(n) for j in range(n) for k_ in range(n)),
        2*hh*tau.dot(dtau),
    ]
    polys = [sp.Poly(sp.expand(p),*h) for p in covariants+contractions]
    powers = sorted(set().union(*(set(p.monoms()) for p in polys)))
    return sp.Matrix([[p.coeff_monomial(t) for p in polys] for t in powers])


def main():
    n = int(sys.argv[1]) if len(sys.argv)>1 else 3
    rng = random.Random(7091551+n)
    rows = []
    for i in range(5):
        rows.append(sample(n,rng))
        m = sp.Matrix.vstack(*rows)
        ns = m.nullspace()
        print(json.dumps({'dimension':n,'samples':i+1,'rank':m.rank(),'nullity':len(ns),'nullspace':[[str(x) for x in z] for z in ns]}),flush=True)
        if not ns: break
    result = {'dimension':n,'samples':len(rows),'rank':m.rank(),'columns':['Gram','C_trace','trace_square','normC_metric','normTrace_metric','divE','h_lapE','normh_lapdivE','normh_h_lap2E'],'nullspace':[[str(x) for x in z] for z in ns],'scope':'Finite exact sample search for universal quadratic Killing-covariant identities; no claim of full tensor classification or conjecture proof.'}
    Path(__file__).with_name(f'quadratic-killing-n{n}.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
