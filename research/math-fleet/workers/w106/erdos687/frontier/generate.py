"""Build exact certificates for the weighted residue-class relaxation."""
from fractions import Fraction
from functools import reduce
from itertools import product
from math import lcm
from pathlib import Path
import json
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

PRIMES = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
CASES = {31:58,37:66,41:74,43:90,47:100,53:106}
PROFILES = list(product(range(2),range(3),range(5)))
ROOT = Path(__file__).resolve().parent

def program(x, length, residues, prime_order=None):
    order = PRIMES if prime_order is None else prime_order
    primes = [p for p in order[len(residues):] if p <= x]
    sites = [n for n in range(1,length+1) if all(n%p!=r for p,r in zip(order,residues))]
    rows = [(p,r) for p in primes for r in range(p) if any(n%p==r for n in sites)]
    hits = np.array([[n%p==r for p,r in rows] for n in sites],dtype=int)
    families = np.array([[p==q for p,r in rows] for q in primes],dtype=int)
    A = np.vstack((-hits, families))
    b = np.r_[-np.ones(len(sites)), np.ones(len(primes))]
    return primes,sites,rows,A,b

def fractional(x,length,residues,prime_order=None):
    primes,sites,rows,A,b = program(x,length,residues,prime_order)
    res = linprog(np.ones(len(rows)),A_ub=A,b_ub=b,bounds=(0,None),method='highs')
    if res.success:
        vals=[Fraction(float(w)).limit_denominator(1000000) for w in res.x]
        common=reduce(lcm,(w.denominator for w in vals),1)
        nums=[int(w*common) for w in vals]
        assert all(sum(w for (q,r),w in zip(rows,nums) if p==q)<=common for p in primes)
        assert all(sum(w for (p,r),w in zip(rows,nums) if n%p==r)>=common for n in sites)
        return {'type':'fractional','denominator':common,'rows':[[p,r,w] for (p,r),w in zip(rows,nums) if w]}
    assert res.status==2
    # Search the separating site weights directly. The resulting integers,
    # including negative solver status alternatives, are all checked without floats.
    C=np.array([[int(n%p==r) for n in sites]+[-int(p==q) for q in primes] for p,r in rows])
    B=np.vstack((C,[-1]*len(sites)+[1]*len(primes)))
    res=linprog([1]*len(sites)+[0]*len(primes),A_ub=B,b_ub=[0]*len(rows)+[-1],bounds=(0,None),method='highs')
    assert res.success
    vals=[Fraction(float(v)).limit_denominator(1000000) for v in res.x[:len(sites)]]
    common=reduce(lcm,(w.denominator for w in vals),1)
    nums=[int(w*common) for w in vals]
    caps=[max(sum(w for n,w in zip(sites,nums) if n%p==r) for r in range(p)) for p in primes]
    assert sum(nums)>sum(caps)
    return {'type':'weights','sites':[[n,w] for n,w in zip(sites,nums) if w]}

def witness(x,length):
    for residues in PROFILES:
        primes,sites,rows,A,b=program(x,length,residues)
        n=len(rows)
        sol=milp(np.zeros(n),integrality=np.ones(n),bounds=Bounds(np.zeros(n),np.ones(n)),
                 constraints=LinearConstraint(A, -np.inf, b),options={'time_limit':10})
        if sol.x is not None:
            assignment=dict(zip(PRIMES[:3],residues))
            assignment.update({p:r for (p,r),v in zip(rows,sol.x) if v>0.5})
            if all(any(n%p==r for p,r in assignment.items()) for n in range(1,length+1)):
                return {p:assignment.get(p,0) for p in PRIMES if p<=x}
    raise RuntimeError(('unresolved witness',x))

if __name__=='__main__':
    data={}
    for x,length in CASES.items():
        certs=[dict(profile=rs,**fractional(x,length,rs)) for rs in PROFILES]
        if x==53:
            def refine(c):
                if c['type']=='weights':
                    return
                rs=c['profile']
                prime=PRIMES[len(rs)]
                if len(rs)>5:
                    raise ValueError(('unexpected search depth',rs))
                c['children']=[dict(profile=tuple(rs)+(r,),**fractional(x,length,tuple(rs)+(r,))) for r in range(prime)]
                for ch in c['children']:
                    refine(ch)
            for c in certs:
                refine(c)
        lower=witness(x,length-1)
        data[x]={'length':length,'lower_witness':lower,'profiles':certs}
        print(x, sum(c['type']=='weights' for c in certs),len(certs),flush=True)
        (ROOT/'certificates.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
