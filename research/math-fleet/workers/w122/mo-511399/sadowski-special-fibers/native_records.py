"""Replay generalized Pell searches with independent integer norm tests in GMP."""
from functools import lru_cache
from itertools import product
from math import isqrt, prod
from pathlib import Path
import subprocess
from sympy import sqrt_mod

@lru_cache(maxsize=16384)
def roots_for(residue, modulus):
    roots = tuple(map(int, sqrt_mod(residue, modulus, all_roots=True)))
    assert len(roots)==len(set(roots)) and all((x*x-residue)%modulus==0 for x in roots)
    return roots

def records(D,k,k_factors,limit):
    from pell_fibers import records as ordinary
    assert prod(p**e for p,e in k_factors.items())==k
    if limit<k:return
    if isqrt(D)**2==D:
        yield from ordinary(D,k,k_factors,limit)
        return
    tables=[]
    for p,e in k_factors.items():
        entries=[(1,(0,))]
        for j in range(1,e+1):
            m=p**(2*j);roots=roots_for(D%m,m)
            if roots:entries.append((m,roots))
        tables.append(entries)
    lines=[f'{D} {k} {limit}']
    for terms in product(*tables):
        residues=[0];mod=1
        for m,choices in terms:
            if m==1:continue
            inv=pow(mod,-1,m)
            residues=[r+mod*((inv*(s-r))%m) for r in residues for s in choices]
            mod*=m
        assert len(residues)==len(set(residues))==prod(len(s) for m,s in terms)
        assert all(0<=z<mod and (z*z-D)%mod==0 for z in residues)
        lines.extend(f'{mod} {z}' for z in residues)
    p=subprocess.run([str(Path(__file__).resolve().with_name('norm_streams'))],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
    assert not p.stderr
    for line in p.stdout.splitlines():
        u,v=map(int,line.split());assert 0<u<=limit and v>0 and u*u-D*v*v==k*k
        yield u,v

if __name__=='__main__':
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'squarepair'))
    from pell_fibers import records as ordinary, factors
    from fast_project import fast_records
    count=0
    for D in range(1,37):
        for k in (1,2,3,5,6,12,25,36,49):
            f=factors(k);args=(D,k,f,10**26)
            assert sorted(ordinary(*args))==sorted(records(*args))==sorted(fast_records(*args))
            count+=1
    print('Verified',count,'three-way norm enumerations')
