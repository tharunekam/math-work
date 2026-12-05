"""Trace all odd residues for non-squarefree odd-support indices at t=1."""
from hashlib import sha256
from math import gcd
import json

from supplier_path_certificate import check_missing, small_primes


def mersenne_is_prime(p):
    """Lucas–Lehmer for odd prime exponents, after exact trial division."""
    if p not in small_primes(p):
        return False
    m = (1 << p) - 1
    term = 4
    for _ in range(p-2):
        term = (term*term-2) % m
    return term == 0


def check():
    assert mersenne_is_prime(5) and not mersenne_is_prime(11)
    small = [s for s in range(3,209,2)
             if mersenne_is_prime(2*s+1) and mersenne_is_prime(2*s+3)]
    assert not small
    eligible = [r for r in range(1,1260,2) if gcd((2*r+1)*(2*r+3),1260)==1]
    rows = [(r, check_missing(None, period=1260,residue=r,horizon=34,lower_bound=209))
            for r in eligible]
    assert [r for r, row in rows if row['unresolved']] == [1259]
    missing = [check_missing(k) for k in range(1,31)]
    assert all(row['unresolved']==0 for row in missing)
    return {'forced_ranks':len(missing), 'forced_visited':sum(r['visited'] for r in missing),
            'small_odd_s':len(range(3,209,2)), 'eligible_classes':len(eligible),
            'visited':sum(row['visited'] for _,row in rows), 'remaining_residues':[1259],
            'class_trace_sha256':sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()}


if __name__=='__main__':
    print(json.dumps(check(),indent=2))
