"""Verify exact case coverage and print its aggregate after a previously checked induction prefix."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('prior',type=Path);p.add_argument('parts',type=Path,nargs='+');p.add_argument('--n',type=int,required=True);p.add_argument('--upper',type=int,required=True)
a=p.parse_args()
lines=a.prior.read_bytes().splitlines(keepends=True)
assert len(lines)>=a.n and a.n>1
prior=b''.join(lines[:a.n]); vals=[0]
for i,r in enumerate(csv.DictReader(prior.decode().splitlines(),delimiter='\t'),1):
    v=int(r['upper']);assert int(r['n'])==i and int(r['counterexamples'])==0 and v in (vals[-1],vals[-1]+1)
    assert r['method']==('exhaustive' if v==vals[-1] else 'deletion')
    vals.append(v)
assert len(vals)==a.n and vals[1]==1 and vals[-1]==a.upper
k=a.upper+1
def span(m):return next((x-1 for x in range(1,a.n) if vals[x]>=m),a.n-1)
# Independently reconstruct every feasible ordered prefix from the full combinations.
from itertools import combinations
depth=min(3,k-2)
expected=[]
for comb in combinations(range(1,a.n-1), depth):
    pts=(0,*comb)
    if all(pts[j]-pts[i]>=span(j-i+1) for j in range(1,len(pts)) for i in range(j)) and all(a.n-1-pts[j]>=span(k-j) for j in range(1,len(pts))):
        expected.append(comb)
observed={}
totals={key:0 for key in ('nodes','domain_prunes','count_prunes','counterexamples')}
for part in a.parts:
    with part.open() as f:
        for r in csv.DictReader(f,delimiter='\t'):
            i=int(r['ordinal']); assert i not in observed and i in range(len(expected))
            at=tuple(map(int,r['prefix'].split(','))) if r['prefix'] else ()
            assert at==expected[i] and (int(r['n']),int(r['upper']),int(r['total']))==(a.n,a.upper,len(expected))
            assert r['prior_bounds']==','.join(map(str,vals[1:]))
            observed[i]=at
            for key in totals:
                v=int(r[key]);assert v>=0;totals[key]+=v
assert len(observed)==len(expected) and totals['counterexamples']==0
print(json.dumps({'n':a.n,'upper':a.upper,'previous_rows':a.n-1,
    'previous_complete_prefix_sha256':hashlib.sha256(prior).hexdigest(),'distinct_verified_prefixes':len(observed),**totals},indent=2))
