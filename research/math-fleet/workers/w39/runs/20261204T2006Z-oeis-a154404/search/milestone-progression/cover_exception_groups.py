"""Use sparse integer covering constraints to cover observed exceptional (s,t) simultaneously.

The solver proposes residue classes. Explicit CRT and direct modular checks validate every
returned cover, without relying on an assertion of optimality from the mixed integer solver.
"""
import argparse
import json
from math import log, prod
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
from sympy import primerange
from verify_candidate import fib_pair, sums
from math import comb

ANCHORS = {
    84946903395355: [(16,7),(30,25),(35,7),(67,1)],
    474054960312427: [(25,1),(38,15),(48,5),(60,22)],
    225209065861585: [(37,15),(46,1),(51,25),(52,15)],
    317279219073895: [(36,24),(36,25),(44,7),(61,1)],
    995239438055281: [(6,11),(14,1),(20,15),(49,1)],
    710360539146973: [(4,7),(12,25),(36,5),(48,10)],
}

def lift(ps):
    n, m = 0, 1
    for p, r in sorted(ps):
        n += m*((r-n)*pow(m,-1,p)%p)
        m *= p
    return n,m

def solve(fixes,limit,pmax,budget,penalty,seed,timeout):
    from sympy import isprime
    anchors={}
    for n,pairs in ANCHORS.items():
        ps={n-x for x in sums(n) if isprime(n-x)}
        got=[]
        for s,t in pairs:
            x=fib_pair(s)[0]+comb(2*t,t)//(t+1)
            got.append(n-x)
            anchors[x]=(s,t)
        assert sorted(ps)==sorted(got)
    slots=[x for x in sums(limit) if all(x%p!=r for p,r in fixes)]
    required=sorted(set(anchors)&set(slots))
    fixed_product=prod(p for p,_ in fixes)
    primes=[p for p in primerange(2,pmax+1) if p not in dict(fixes)]
    # If only minimizing modulus, residues that hit no anchored index are irrelevant.
    keys=[(p,r) for p in primes for r in sorted({x%p for x in (slots if penalty else required)})]
    lookup={k:i for i,k in enumerate(keys)}
    soft=[x for x in slots if x not in required] if penalty else []
    nr=len(keys)+len(soft)
    I=[];J=[];D=[]; lo=[];hi=[]
    def constraint(row,a,b):
        i=len(lo)
        for j,v in row:
            I.append(i);J.append(j);D.append(v)
        lo.append(a);hi.append(b)
    for p in primes:
        constraint([(i,1) for i,(q,_) in enumerate(keys) if p==q],0,1)
    for x in required:
        constraint([(lookup[p,x%p],1) for p in primes],1,np.inf)
    for j,x in enumerate(soft):
        constraint([(lookup[p,x%p],1) for p in primes]+[(len(keys)+j,1)],1,np.inf)
    costs=[log(p) for p,r in keys]
    if budget:
        constraint(list(enumerate(costs)),-np.inf,log(budget/fixed_product)+1.e-10)
    import random
    rn=random.Random(seed)
    target=[v+(rn.random()-.5)*.05 for v in costs]+[penalty]*len(soft)
    A=coo_matrix((D,(I,J)),shape=(len(lo),nr)).tocsc()
    out=milp(target,integrality=np.ones(nr),bounds=Bounds(np.zeros(nr),np.ones(nr)),
             constraints=LinearConstraint(A,np.array(lo),np.array(hi)),options={'time_limit':timeout})
    if out.x is None:
        return {'solver_status':out.message,'fixed':fixes,'no_incumbent':True}
    ps=sorted(fixes+[k for k,v in zip(keys,out.x) if v>.5])
    a,m=lift(ps)
    assert len(dict(ps))==len(ps) and all(a%p==r for p,r in ps)
    assert all(any(x%p==r for p,r in ps) for x in anchors)
    if budget:assert m<=budget
    return {'solver_status':out.message,'fixed':fixes,'modulus':m,'residue':a,
            'prime_residues':ps,'distinct_eligible_shifts_at_upper_bound':len(sums(limit)),
            'eligible_shifts_surviving_fixed_cover':sum(all(x%p!=r for p,r in ps) for x in sums(limit)),
            'upper_bound':limit, 'uncovered_anchors':0,'anchor_count':len(anchors),'prime_limit':pmax,
            'budget':budget,'uncovered_penalty':penalty,'tie_seed':seed}

if __name__=='__main__':
    import sys
    fixed=[tuple(map(int,k.split('='))) for k in sys.argv[1].split(',')]
    print(json.dumps(solve(fixed,*map(int,sys.argv[2:5]),float(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]))))
