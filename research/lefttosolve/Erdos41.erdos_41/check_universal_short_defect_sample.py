"""Exhaustive subgroup traces on ten actual primitive equations of one cubic B3 row."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json

from sympy import Matrix, zeros
from sympy.matrices.normalforms import hermite_normal_form


def main():
    sites=(0,1,4,26,38,83,126)
    n=len(sites)
    sums=[sum(t) for t in combinations_with_replacement(sites,3)]
    assert len(sums)==len(set(sums))
    rows=[]
    for offset in (0,1):
        support=tuple(range(offset,offset+6))
        pool=[t for t in combinations(support,3) if offset in t][:5]
        for t in pool:
            row=tuple(int(i in t)-(i in support and i not in t) for i in range(n))
            defect=sum(x*y for x,y in zip(row,sites))
            assert 0<abs(defect)<300 and sum(sorted(sites)[-3:])<300<=n**3
            rows.append(row if defect>0 else tuple(-x for x in row))
    e=len(rows)
    full=(1<<e)-1
    @lru_cache(None)
    def lattice(mask):
        entries=[r for i,r in enumerate(rows) if mask>>i&1]
        return hermite_normal_form(Matrix(entries).T if entries else zeros(n,0))
    traces={}
    for subset in range(1<<e):
        trace=sum(1<<i for i in range(e) if lattice(subset)==lattice(subset|1<<i))
        traces[subset]=trace
    all_traces=set(traces.values())
    max_irredundant=0
    for mask in range(1<<e):
        irredundant=all(not traces[mask^(1<<i)]>>i&1 for i in range(e) if mask>>i&1)
        shattered=len({t&mask for t in all_traces})==2**mask.bit_count()
        assert irredundant==shattered
        if shattered:max_irredundant=max(max_irredundant,mask.bit_count())
    ratios={}
    for denom in (2,3,4):
        # Relative-range guarantee with kappa equal to 1/denom, checked for every subgroup.
        good=[]
        bad_ranges=[full^t for t in all_traces if (full^t).bit_count()*denom>=e]
        for k in range(1,e+1):
            for picked in combinations(range(e),k):
                sample=sum(1<<i for i in picked)
                if all(4*denom*(sample&r).bit_count()>=k for r in bad_ranges):
                    good.append(list(picked))
            if good:break
        assert good
        ratios['1/'+str(denom)]=dict(minimum=k,minimumSamples=len(good),example=good[0],largeRanges=len(bad_ranges))
    tested=0
    for modulus in (2,3,4):
        rhs=[i*i+2*i+1 for i in range(e)]
        decoded={}
        for x in product(range(modulus),repeat=n):
            evals=[sum(a*b for a,b in zip(x,r))%modulus for r in rows]
            mask=sum(1<<i for i,y in enumerate(evals) if y==rhs[i]%modulus)
            # A greedy integral basis of passing rows recovers its passing trace with this witness.
            selected=0
            for i in range(e):
                if mask>>i&1 and not (traces[selected]>>i&1):
                    selected|=1<<i
            recovered=sum(1<<i for i,y in enumerate(evals) if traces[selected]>>i&1 and y==rhs[i]%modulus)
            assert recovered==mask
            assert decoded.setdefault(selected,mask)==mask
            tested+=1
    print(json.dumps(dict(sites=n,rows=e,subfamilies=2**e,subgroupTraces=len(all_traces),
                          actualVCDimension=max_irredundant,inhomogeneousChecks=tested,
                          relativeSamples=ratios),indent=2))

if __name__=='__main__':
    main()
