"""Exact checks of parity normalization and fixed-size dependent rounding."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
import json

def phase_check(A):
    n,j=24,3
    # sqrt(n) times the normalized cosine on the even parity circle.
    c=[2*[1,0,-1,0][(i//2)%4] if i%2==0 else 0 for i in range(n)]
    occupancies={d:sum((a+d in A) for a in A) for d in range(1,n)}
    averaged=F(sum(sum(c[(a+y)%n] for a in A)**2 for y in range(n)),n)
    # cos(2 pi j d/n) is integral on the even ordinary differences.
    exact=len(A)+2*sum(P*[1,0,-1,0][(d//2)%4] for d,P in occupancies.items() if d%2==0)
    assert averaged==exact
    return {"A":sorted(A),"n":n,"j":j,"scaled_phase_average":str(averaged)}

def round_law(marginals):
    outputs=defaultdict(F)
    def rec(x,prob):
        frac=[i for i,z in enumerate(x) if 0<z<1]
        if not frac:
            outputs[tuple(x)]+=prob
            return
        i,j=frac[:2]
        plus=min(1-x[i],x[j])
        minus=min(x[i],1-x[j])
        xp=x.copy();xm=x.copy()
        xp[i]+=plus;xp[j]-=plus
        xm[i]-=minus;xm[j]+=minus
        rec(xp,prob*minus/(plus+minus))
        rec(xm,prob*plus/(plus+minus))
    rec(list(marginals),F(1))
    return outputs

p=[F(1,4),F(2,3),F(1,2),F(3,4),F(1,3),F(1,2)]
law=round_law(p)
assert sum(law.values())==1 and all(sum(x)==3 for x in law)
for i in range(len(p)):
    assert sum(q*x[i] for x,q in law.items())==p[i]
for i,j in combinations(range(len(p)),2):
    assert sum(q*x[i]*x[j] for x,q in law.items())<=p[i]*p[j]
for d in range(len(p)):
    cond=[sum(q*(1-x[d])*x[i] for x,q in law.items())/(1-p[d]) for i in range(len(p))]
    assert cond[d]==0
    assert sum(abs(a-b) for a,b in zip(cond,p))==2*p[d]
    assert all(cond[i]>=p[i] for i in range(len(p)) if i!=d)
assert F(3,4096)>=F(1,2048)
print(json.dumps({"phase_checks":[phase_check(set(A)) for A in [[0,1,4,10,12,17],[0,2,3,7,11],[1,5,6,9,18,21]]],
                  "rounding":{"coordinates":len(p),"states":len(law),"total_probability":"1",
                              "fixed_size":3,"marginals":"exact","pair_covariances":"nonpositive",
                              "all_missing_conditional_l1_distances":"exactly 2R_d"},
                  "scope":"Finite checks of the two algebraic ingredients. The manuscript proves the uniform continuous-frequency estimate."},indent=2))
