"""Exact difference census for protected-endpoint completions of fixed prefix rows."""
from pathlib import Path
import json
import sys
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from verify_residues import first_primes

def census(row):
    k=row['prime_count']; primes=first_primes(k); maxgap=row['gap']
    # only even sites survive row 2; use indices site/2.
    assert row['residues'][0]==1
    free=np.ones(maxgap//2+1,dtype=np.bool_)
    found=np.zeros_like(free);result=[]
    valid_prefixes=sorted(set([k*i//40 for i in range(1,40)]+[k-int(row['final_singleton_repairs'])]))
    for j in range(1,k-1):
        p=primes[j]; r=row['residues'][j]; a=(r*pow(2,-1,p))%p
        free[a::p]=False
        i=j+1;m=k-i;q=primes[i]
        if i not in valid_prefixes or m<3 or q*q<=maxgap or m-1<=2*(maxgap//q):continue
        sites=np.flatnonzero(free)
        # Any at most m intervening surviving sites can be assigned distinct fresh rows.
        for h,x in enumerate(sites[:-1]):
            diffs=sites[h+1:h+m+2]-x
            found[diffs]=True
        missing=np.flatnonzero(~found[1:])+1
        result.append([i,q,m,len(sites),int(np.count_nonzero(found)),int(missing[0]*2) if len(missing) else None])
    missing=np.flatnonzero(~found[1:])+1
    return {'prime_count':k,'cutoff':primes[-1],'largest_distance_tested':maxgap,'certified_even_gaps':int(np.count_nonzero(found)),'first_uncertified_even':int(2*missing[0]) if len(missing) else None,'last_certified_even':int(2*np.flatnonzero(found)[-1]),'prefixes':result}

if __name__=='__main__':
    rows=json.loads(Path(sys.argv[1]).read_bytes())
    print(json.dumps([census(row) for row in rows],separators=(',',':')))
