"""All ordered positive real squared palettes on feasible three generic spectra."""
from functools import lru_cache
from pathlib import Path
import json,sys
from collections import Counter
import sympy as s
from three_parameters import setup,vars
@lru_cache(None)
def solve(g,n):
    Z=vars[:n];p=[s.sympify(v,locals={str(x):x for x in Z}) for v in g]
    V=s.solve_poly_system(p,*Z,strict=True)
    assert V is not None
    return tuple(t for t in V if all(real(v) for v in t))
@lru_cache(None)
def real(v):
    r=v.is_real; assert r is not None,v
    return r
@lru_cache(None)
def positive(v):
    g=v.is_positive;assert g is not None,v
    return g
def run(path):
    tally=Counter();P={}
    for row in map(json.loads,open(path)):
        if not row['branches']:continue
        L,Z,raw,spec=setup(row['input']);tally['nonempty_patterns']+=1
        for branch in row['branches']:
            assert branch['dim']=='finite';tally['finite_basis_occurrences']+=1
            for sol in solve(tuple(branch['G']),len(Z)):
                t=dict(zip(Z,sol));V=tuple(s.expand(g.subs(t)) for g in L)
                tally['real_root_occurrences']+=1
                if not all(positive(d) for d in [V[0]]+[b-a for a,b in zip(V,V[1:])]):continue
                assert all(s.expand(v.subs(t))==0 for v in raw)
                tally['ordered_occurrences']+=1;P.setdefault(tuple(map(str,V)),0);P[tuple(map(str,V))]+=1
    return {'counts':dict(tally),'palettes':[{'squared':v,'occurrences':p} for v,p in sorted(P.items())]}
if __name__=='__main__':print(json.dumps(run(sys.argv[1]),indent=2))
