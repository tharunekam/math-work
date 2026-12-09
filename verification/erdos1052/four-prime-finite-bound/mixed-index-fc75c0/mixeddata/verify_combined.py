"""Recheck every mixed-index certificate using only Python's standard library."""
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
TABLE=json.loads((HERE/'combined.json').read_text())
CERTS=json.loads((HERE/'combined-lucas.json').read_text())
EXCEPTIONS={23,41,53,97}
AVOID=prod([2,5,*EXCEPTIONS])
RESIDUALS=(2657,3761)

@cache
def prime(n):
    if n==2:return True
    if n<2:return False
    cert=CERTS[str(n)]
    base,fs=cert['g'],cert['factors']
    return (fs and all(2<=f<n and prime(f) for f in fs)
            and prod(fs)==n-1 and 1<base<n and pow(base,n-1,n)==1
            and all(pow(base,(n-1)//f,n)!=1 for f in set(fs)))

def trial_prime(n):
    return n>1 and all(n%d!=0 for d in range(2,isqrt(n)+1))

def check(row):
    r,p,d=row['r'],row['p'],row['d']
    assert trial_prime(r) and 131<=r<=4096 and r%8==3
    assert p in (0,*RESIDUALS) and d==(p or 1)*r
    F,path,t=row['F'],row['path'],row['terminal']
    if F:
        assert F>1 and not path and not t
        assert F%3==2 and gcd(F,AVOID)==1 and pow(4,d,F)==F-1
        return
    known={2}
    def divides_component(source,mod):
        assert source in known
        if source==2:assert pow(4,d,mod)==mod-1
        else:assert source not in EXCEPTIONS and (source+1)%mod==0
    for source,v in path:
        assert v>2 and prime(v)
        divides_component(source,v)
        known.add(v)
    v,*donors=t
    assert 1<=len(donors)<=2 and len(donors)==len(set(donors))
    assert v>2 and v not in EXCEPTIONS and prime(v)
    for source in donors:
        divides_component(source,v**(3-len(donors)))

def main():
    for row in TABLE:check(row)
    all_pairs={(p,r) for p in RESIDUALS for r in range(131,4097,8) if trial_prime(r)}
    covered=[(p,row['r']) for row in TABLE for p in (RESIDUALS if row['p']==0 else [row['p']])]
    assert len(covered)==len(set(covered)) and set(covered)<=all_pairs
    print(json.dumps(dict(prime_indices=len(all_pairs)//2,available_pairs=len(all_pairs),covered_pairs=len(covered),
                        rows=len(TABLE),composite_seed_rows=sum(bool(r['F']) for r in TABLE),
                        successor_rows=sum(not r['F'] for r in TABLE),remaining=sorted(all_pairs-set(covered)),
                        lucas_primes=len(CERTS)),sort_keys=True))
if __name__=='__main__':main()
