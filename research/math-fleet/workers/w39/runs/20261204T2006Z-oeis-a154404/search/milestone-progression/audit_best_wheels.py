"""Independently verify all reported leaders and count all searched residue states."""
from itertools import combinations
import json
from math import prod
from pathlib import Path
import sys
from sympy import factorint, primerange
from verify_candidate import sums

for path in map(Path,sys.argv[1:]):
    rec=json.loads(path.read_text())
    base=rec['fixed_modulus'];a=rec['fixed_residue'];budget=rec['product_budget'];limit=rec['prime_limit']
    ps=[p for p in primerange(2,limit+1) if base%p]
    states=0
    max_subset=0
    while max_subset<len(ps) and prod(ps[:max_subset+1])*base<=budget:max_subset+=1
    for sz in range(max_subset+1):
        for subset in combinations(ps,sz):
            product=prod(subset)
            if base*product<=budget:states+=product
    assert states==rec['states_exhausted']
    shifts=sums(rec['endpoint'])
    for r,m,score in rec['leaders']:
        assert m<=budget and m%base==0 and r%base==a and 0<=r<m
        extra=factorint(m//base)
        assert all(q<=limit and q not in factorint(base) and e==1 for q,e in extra.items())
        factors=set(factorint(base))|set(extra)
        assert sum(all(x%p!=r%p for p in factors) for x in shifts)==score
    print(json.dumps({'receipt':path.name,'leaders_rechecked':len(rec['leaders']),
                      'crt_states_recounted':states,'full_shifts_recomputed':len(shifts)}))
