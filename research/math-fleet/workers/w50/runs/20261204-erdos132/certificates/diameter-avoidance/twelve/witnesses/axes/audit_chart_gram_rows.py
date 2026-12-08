"""Expand the two measured row identities exactly over a sparse integer polynomial ring."""
import json
from itertools import product
from pathlib import Path

VARIABLES = 11
ZERO_EXPONENT = (0,) * VARIABLES

def variable(index):
    return {tuple(int(i == index) for i in range(VARIABLES)): 1}


def add(*polynomials):
    out = {}
    for polynomial in polynomials:
        for exponent, coefficient in polynomial.items():
            out[exponent] = out.get(exponent, 0) + coefficient
    return {e: n for e, n in out.items() if n}


def scale(n, polynomial):
    return {e: n*a for e, a in polynomial.items() if n*a}


def minus(p, q):
    return add(p, scale(-1, q))


def mul(*polynomials):
    out = {ZERO_EXPONENT: 1}
    for p in polynomials:
        result = {}
        for (a, u), (b, v) in product(out.items(), p.items()):
            exponent = tuple(i+j for i, j in zip(a, b))
            result[exponent] = result.get(exponent, 0) + u*v
        out = {e: n for e, n in result.items() if n}
    return out


def square(p):
    return mul(p, p)


def row_terms(values):
    A, C, ab, oi, ai, bi, po, pa, pb, pi = values
    T = minus(add(A, C), ab)
    G = minus(scale(4, mul(A, C)), square(T))
    U, V = minus(add(A, po), pa), minus(add(C, po), pb)
    W, Z = minus(add(A, oi), ai), minus(add(C, oi), bi)
    return (
        (mul(G, minus(minus(pi, po), oi)), mul(minus(scale(2, mul(C, W)), mul(T, Z)), U),
         mul(minus(scale(2, mul(A, Z)), mul(T, W)), V)),
        (mul(C, square(U)), scale(-1, mul(T, U, V)), mul(A, square(V)), scale(-1, mul(G, po))),
    )


def audit():
    sites = [(variable(2*i), variable(2*i+1)) for i in range(5)]
    common_scale = variable(10)
    def metric(i, j):
        return add(*(square(minus(a,b)) for a,b in zip(sites[i],sites[j])))
    pairs = [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(4,0),(4,1),(4,2),(4,3)]
    squared = [metric(i,j) for i,j in pairs]
    formal = row_terms([variable(i) for i in range(10)])
    raw = row_terms(squared)
    normalized = row_terms([mul(value,common_scale) for value in squared])
    results = []
    for name, general, pieces, scaled in zip(("source_row","norm_row"),formal,raw,normalized):
        assert all(sum(e)==3 for term in general for e in term)
        assert all(sum(e)==6 for term in pieces for e in term)
        assert all(mul(term,common_scale,common_scale,common_scale)==other
                   for term,other in zip(pieces,scaled))
        total = add(*pieces)
        assert not total and not add(*scaled)
        flips = [len(minus(total,scale(2,term))) for term in pieces]
        assert all(flips)
        results.append({"name":name,"summands":len(pieces),
            "monomials_per_summand":[len(term) for term in pieces],
            "terms_in_union":len(set().union(*(term.keys() for term in pieces))),
            "remaining_coefficients":len(total),"sign_flip_nonzero_terms":flips,
            "homogeneous_metric_degree":3,"coordinate_total_degree":6})
    return results


if __name__=="__main__":
    expected=json.loads(Path(__file__).with_name("chart-gram-expansion.json").read_bytes())
    actual=audit()
    assert actual==expected["independent_symbolic_results"]
    print(json.dumps(actual,indent=2))
