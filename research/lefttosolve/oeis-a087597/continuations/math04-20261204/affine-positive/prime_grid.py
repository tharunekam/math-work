"""Finite certificates for translated grids in decimal prefix cells; all operations are integral."""
import hashlib
import json
from pathlib import Path


def prefixes(n,m,cell):
    q=10**m
    return [(2*q*j+2*cell+1)//(2*n) for j in range(n)]


def differences(b):
    h,t,u=b//100,b//10%10,b%10
    return 10*abs(h-t)+abs(t-u)


def pair_test(n):
    # Each sorted tuple retains the block VALUES, not just their frequency spectrum.
    inputs={tuple(sorted(differences(b) for b in prefixes(n,3,i))) for i in range(1000)}
    outputs={tuple(prefixes(n,2,i)) for i in range(100)}
    return dict(grid=n,distinct_input_multisets=len(inputs),distinct_output_multisets=len(outputs),
                constant_input_multisets=sum(row[0]==row[-1] for row in inputs),
                shared_multisets=len(inputs&outputs))


def constant_digits(n):
    found=set()
    for i in range(100):
        vals={abs(b//10-b%10) for b in prefixes(n,2,i)}
        if len(vals)==1:found.update(vals)
    return sorted(found)


def prime(n):
    return n>=2 and all(n%p for p in range(2,1+int_sqrt(n)))


from math import isqrt as int_sqrt


if __name__=='__main__':
    rows=[pair_test(p) for p in (3,7,11,13,17,19,23,29)]
    assert all(r['shared_multisets']==0 for r in rows)
    assert all(r['constant_input_multisets']==0 for r in rows[1:])
    checks={n:constant_digits(n) for n in (9,81)}
    assert checks=={9:[0,1,5],81:[]}
    exceptional=[p for p in range(7,488) if prime(p) and pow(10,p-1,p*p)==1]
    assert exceptional==[487]
    print(json.dumps(dict(grid_checks=rows,stationary_digit_sets=checks,
                          base_ten_wieferich_primes_inclusive_7_to_487=exceptional,
                          source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()),indent=2))
