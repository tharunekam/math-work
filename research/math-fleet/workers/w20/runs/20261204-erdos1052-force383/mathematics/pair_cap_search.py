"""Price singleton+pair terminal costs, and bound higher costs analytically.

With >=3 prime-token occurrences in a cost d, each occurrence q gives
r >= max(N, 2*q*m^2-1), m=min(tokens), for an actual terminal r. Each of
three occurrences pays >=2/(3*(r-1)), thus their product covers (r+1)/(r-1).
For each possible pair the finite producer instead checks its actual rounded
dyadic charge against the two additive weights; singleton rows are explicit.
This file is an exact arithmetic exploration; no proof or runtime acceptance.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from itertools import combinations
import json,time
import singleton_half_search as sh
from audit_linear_caps import S,cd,bound_product,pure,price,prime_floor

def paircap(s,n,d):
    ps,_,N=s; m=min(ps,default=1);mult=Counter(ps)
    weights={q:max(price(prime_floor(q,N))-S,
                   cd(2*S,3*(max(N,2*q*m*m-1)-1))) for q in ps}
    pairs=sorted({(q*t,min(q,t),max(q,t)) for q,t in combinations(ps,2)})
    for z,q,t in pairs:
        C=price(prime_floor(z,N))
        extra=C-S-weights[q]-weights[t]
        if extra>0:
            if q==t: weights[q]+=cd(extra,2)
            else:
                u=min((q,t),key=lambda p:(mult[p],-weights[p],p))
                weights[u]+=extra
        assert C<=S+weights[q]+weights[t]
    return cd(bound_product(S+weights[q] for q in ps)*pure(N),S)*d<S*n

def run(label):
    c=Counter();stats=sh.Stats();start=time.monotonic()
    def dfs(s,dep):
        n,d=sh.ratio(s);c['max_depth']=max(c['max_depth'],dep)
        if sh.singleton_half(s,n,d): c['linear_leaf']+=1;return
        if paircap(s,n,d):c['pair_leaf']+=1;c['pair_token_terms']+=len(s[0]);return
        ks,why=sh.children(s,n,d,stats);assert why is None,why
        c['branches']+=1
        for _,k in ks:dfs(k,dep+1)
    dfs(sh.ROOTS[label][1],0)
    c['nodes']=c['branches']+c['linear_leaf']+c['pair_leaf']
    return dict(root=label,counts=dict(c),seconds=round(time.monotonic()-start,3),official_checked=False)
if __name__=='__main__':
    rows=[run(k) for k in sh.ROOTS]
    print(json.dumps(rows))
    (Path(__file__).resolve().parent/'threshold-search'/'pair-cap-audit.json').write_text(json.dumps(rows,indent=2)+'\n')
