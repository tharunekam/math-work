"""Verify each binary exponent certificate using only integer arithmetic."""
import json
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import sys

def check(data):
    certificates = data['lucas']
    def trial_prime(n):
        return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))
    @lru_cache(None)
    def prime(n):
        if n < 1000:
            return trial_prime(n)
        g, factors = certificates[str(n)]
        assert 1 < g < n and all(1 < q < n and e > 0 and prime(q) for q,e in factors)
        assert len({q for q,_ in factors}) == len(factors)
        return (prod(q**e for q,e in factors) == n-1 and pow(g,n-1,n) == 1
                and all(gcd(pow(g,(n-1)//q,n)-1,n)==1 for q,_ in factors))
    # Check every certificate, including any used solely inside a subsidiary Lucas proof.
    assert all(prime(int(n)) for n in certificates)
    forced = {13}
    witnesses = set()
    for row in data['rows']:
        p, paths = row['p'], row['paths']
        assert p not in witnesses and trial_prime(p) and 1 < p <= data['limit'] and p % 8 == 1
        witnesses.add(p)
        assert len(paths) in (1,2)
        r = paths[0][-1]
        for path in paths:
            assert len(path) >= 2 and path[-1] == r and path[0] in forced | {2}
            assert all(x not in (2,53) and prime(x) for x in (path[1:] if path[0]==2 else path))
            for q,s in zip(path,path[1:]):
                if q==2:
                    assert pow(4,p,s) == s-1
                else:
                    assert (q+1) % s == 0
        if len(paths)==1:
            q = paths[0][-2]
            assert q != 2 and (q+1) % (r*r)==0
        else:
            assert paths[0][-2] != paths[1][-2]
    possible = [p for p in range(17,data['limit']+1,8) if trial_prime(p)]
    unresolved = [p for p in possible if p not in witnesses]
    return {'limit':data['limit'],'number_of_candidate_primes':len(possible),'excluded':len(witnesses),
            'first_without_a_certificate':min(unresolved,default=None),'unresolved':unresolved,
            'recursive_primality_certificates':len(certificates)}
if __name__ == '__main__':
    location=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('least-primes.json')
    print(json.dumps(check(json.loads(location.read_text())),indent=2))
