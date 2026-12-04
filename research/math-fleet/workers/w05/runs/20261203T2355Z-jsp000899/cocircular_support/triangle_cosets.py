"""Necessary equal radial moments of two disjoint U3 triples in a seven-chord circle."""
from collections import Counter
from itertools import combinations
import json
import sympy as s


def run():
    x=s.symbols('x');w=(-1+s.sqrt(-3))/2
    P=lambda f:s.Poly(f,x,extension=w)
    def wp(k):return (1,w,-1-w)[k%3]
    base=[P(3*x*x)]+[P(2*x*x-wp(k)*x**(2+j)-wp(-k)*x**(2-j)) for j in (1,2) for k in range(3)]
    allp=list(combinations(range(7),3));cases=Counter();active=[];zerop=P(0)
    def remove(g,irrelevant):
        f=g.gcd(irrelevant)
        while f.degree()>0:g=g.exquo(f);f=g.gcd(irrelevant)
        return g
    for a,b in combinations(allp,2):
        if set(a)&set(b):continue
        cases['disjoint_triple_pairs']+=1
        S,T=[sum((base[i] for i in ids),zerop) for ids in (a,b)]
        U,V=[sum((base[i]**2 for i in ids),zerop) for ids in (a,b)]
        if S==P(6*x*x) or T==P(6*x*x):cases['sum_forces_unit_radius']+=1;continue
        g=(S-T).gcd(U-V)
        assert not g.is_zero,(a,b)
        for irrelevant in [P(x),S-P(6*x*x)]+[P(x**(3*j)-1) for j in range(1,6)]:g=remove(g,irrelevant)
        if g.degree()>0:active.append({'triples':[a,b],'remaining_gcd':str(g.monic().as_expr()),'factorization':str(g.factor_list())})
        else:cases['no_admissible_phase']+=1
    return {'counts':dict(cases),'remaining':active}


if __name__=='__main__':print(json.dumps(run(),indent=2))
