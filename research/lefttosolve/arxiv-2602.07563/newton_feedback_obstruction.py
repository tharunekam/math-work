"""Exact one-feedback obstruction and natural-diagonal consistency checks."""
import itertools
import json
from pathlib import Path
import sympy as s


def newton_coefficients(poly,nodes,z):
    out=[]
    for a in nodes:
        v=poly.eval(a)
        out.append(v)
        poly,rem=s.div(poly-s.Poly(v,z),s.Poly(z-a,z))
        assert rem.is_zero
    assert poly.is_zero
    return out


def main():
    directory=Path(__file__).resolve().parent
    cases=json.loads((directory/'exact-checks.json').read_text())['cases']
    z=s.Symbol('z')
    trace_cases=[]
    for row in cases:
        k,m,n=[row['parameters'][v] for v in ['k','m','n']]
        C=s.Matrix([[s.Rational(v) for v in a] for a in row['quotient_matrix']])
        if not C.rows:
            continue
        R=s.Rational(m*n,k)
        ds=[R*s.Rational(k-a-b-1,(m-a)*(n-b)) for a in range(k-1) for b in range(k-1-a)]
        assert s.trace(C)==sum(ds)
        assert C.det()==s.prod(ds)
        assert all(0<d<=s.Rational(k-1,k) for d in ds)
        trace_cases.append(row['parameters'])
        if (k,m,n)==(4,4,4):
            p=C.charpoly(z).as_expr()
            nodes=ds
    E=s.Poly(s.cancel((s.prod(z-a for a in nodes)-p)/z),z)
    wanted=s.Rational(17,216)*z**3-s.Rational(389,2592)*z**2+s.Rational(59,648)*z-s.Rational(11,648)
    assert E.as_expr()==wanted
    failures={1:0,2:0}
    for order in set(itertools.permutations(nodes)):
        coefs=newton_coefficients(E,order,z)
        assert not all(v>=0 for v in coefs)
        first=next(i for i,v in enumerate(coefs) if v<0)
        assert first in (1,2)
        failures[first]+=1
    assert failures=={1:144,2:36}
    assert s.Rational(17,216)*s.Rational(7,4)-s.Rational(389,2592)==-s.Rational(1,81)
    # Check the proposed determinant formula independently with symbolic data.
    a=s.symbols('a0:4');v=s.symbols('v0:2')
    A=s.diag(*a)
    for j in range(3):A[j,j+1]=1
    V=s.Matrix([[v[0],v[1],0,0]])
    M=A*(s.eye(4)+s.eye(4)[:,3]*V)
    expected=s.prod(z-x for x in a)-z*(v[0]+v[1]*(z-a[0]))
    assert s.expand(M.charpoly(z).as_expr()-expected)==0
    print(json.dumps({
        'status':'PASS_EXACT_ALGEBRA_AND_COMPLETE_ORDER_OBSTRUCTION',
        'scope':'No all-k spectral theorem or Lean proof is asserted.',
        'natural_diagonal_trace_determinant_cases':trace_cases,
        'case':{'k':4,'m':4,'n':4},
        'nodes':[str(x) for x in nodes],
        'characteristic':str(p),
        'E':str(E.as_expr()),
        'distinct_orders':sum(failures.values()),
        'negative_first_divided_difference':failures[1],
        'negative_second_divided_difference_after_nonnegative_first':failures[2],
        'nonenumerative_upper_bound_for_second':'-1/81',
        'symbolic_multiplicative_feedback_determinant_dimension4':True,
        'node_data':[{'x':str(a),'E':str(E.eval(a)),'derivative':str(s.diff(E.as_expr(),z).subs(z,a))} for a in sorted(set(nodes))]
    },indent=2))


if __name__=='__main__':main()
