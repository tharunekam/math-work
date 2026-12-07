"""Exhaustive list-size and adaptive sampling checks on finite abelian labels."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json

# An integer six-site relation has three +1 and three -1 entries on distinct sites.
# Use two overlapping six-site supports to exercise multiple independent integral pivots.
def input_rows():
    rows=[]
    for offset in (0,1):
        sites=tuple(range(offset,offset+6))
        positives=[p for p in combinations(sites,3) if offset in p]
        for plus in positives[:5]:
            rows.append(tuple(1 if i in plus else -1 if i in sites else 0 for i in range(7)))
    return rows


def audit(modulus, budget, error_limit, targets):
    from sympy import Matrix, eye, zeros
    from sympy.matrices.normalforms import hermite_normal_form
    rows=input_rows()
    n=7
    full=(1<<len(rows))-1
    coords=eye(n)
    @lru_cache(None)
    def lattice(mask):
        active=[v for i,v in enumerate(rows) if mask>>i&1]
        raw=Matrix(active).T if active else zeros(n,0)
        return hermite_normal_form(raw)
    @lru_cache(None)
    def anchors(mask):
        base=lattice(mask)
        nanchors=0
        for i in range(n):
            ext=hermite_normal_form(base.row_join(coords[:,i]))
            if base!=ext:
                nanchors+=1
                base=ext
        assert base==coords
        return nanchors
    m=max(anchors(full^sum(1<<i for i in remove)) for k in range(budget+1)
          for remove in combinations(range(len(rows)),k))
    @lru_cache(None)
    def experiment(mask):
        if anchors(mask)<=m:
            return {mask:Fraction(1)},0
        outside=[i for i in range(len(rows)) if lattice(mask|1<<i)!=lattice(mask)]
        assert len(outside)>budget
        outcomes=Counter()
        depth=0
        for i in outside:
            opts,subdepth=experiment(mask|1<<i)
            depth=max(depth,1+subdepth)
            for terminal,p in opts.items():
                outcomes[terminal]+=p/len(outside)
        return dict(outcomes),depth
    final,depth=experiment(0)
    assert sum(final.values())==1
    errors=Counter()
    for x in product(range(modulus),repeat=n):
        mask=sum(1<<i for i,(v,h) in enumerate(zip(rows,targets))
                 if (sum(a*b for a,b in zip(v,x))-h)%modulus)
        errors[mask]+=1
    minimum=Fraction(1)
    near=sum(num for mask,num in errors.items() if mask.bit_count()<=error_limit)
    for mask in errors:
        if mask.bit_count()<=error_limit:
            suc=sum(p for terminal,p in final.items() if not (mask&terminal))
            minimum=min(minimum,suc)
    assert minimum>=(1-Fraction(error_limit,budget))**depth
    for terminal in final:
        assert sum(count for mask,count in errors.items() if not mask&terminal)<=modulus**m
    assert near*(1-Fraction(error_limit,budget))**depth<=modulus**m
    return dict(modulus=modulus, testedAssignments=modulus**n, robustDeletionBudget=budget,
                corruptions=error_limit, anchorBound=m, samplesAtMost=depth,
                terminalCertificates=len(final), nearSolutions=near,
                minimumPassProbability=str(minimum))


if __name__=='__main__':
    tests=[]
    for mod,J,t in ((2,3,1),(3,2,1),(4,3,2),(5,3,1)):
        planted=[sum((j+1)*v for j,v in enumerate(r)) for r in input_rows()]
        planted[0]+=1
        for h in ([0]*10,planted):
            tests.append(audit(mod,J,t,h))
    print(json.dumps(tests,indent=2))
