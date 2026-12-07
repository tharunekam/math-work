"""Check a sparse 41,999-site certificate by factoring each uncovered signed integer."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path


def factors(n):
    """Distinct prime divisors, using trial division on the remaining cofactor."""
    d = 2
    while d <= isqrt(n):
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        yield n


def signed_site(N, prime):
    value = prime if prime % 5 == 2 else -prime
    assert (value-2) % 5 == 0
    return N+(value-2)//5


def check(certificate):
    x = certificate["cutoff"]
    N = certificate["center"]
    length = 2*N+1
    assigned = {}
    for p,q,r,outside in certificate["moves"]:
        assert q+r == 10*p and q%5 == 2 and r%5 == 3
        assert outside > x and outside % 5 in (2,3)
        assert list(factors(outside)) == [outside]
        assert 0 <= signed_site(N,outside) < length
        for modulus, anchor in ((p,q),(q,p),(r,outside)):
            assert 2 <= modulus <= x and modulus % 5 in (2,3)
            assert list(factors(modulus)) == [modulus] and modulus not in assigned
            assigned[modulus] = signed_site(N,anchor) % modulus
    moved_hits = set()
    for modulus, residue in assigned.items():
        moved_hits.update(range(residue,length,modulus))
    count = {"assigned":len(moved_hits),"factor":0}
    for j in range(length):
        if j in moved_hits:
            continue
        signed = 5*(j-N)+2
        assert abs(signed) > 1
        # An unmoved factor makes its centered row hit j directly.
        witness = next((q for q in factors(abs(signed))
                        if q<=x and q%5 in (2,3) and q not in assigned),None)
        assert witness is not None, j
        assert signed % witness == 0
        count["factor"] += 1
    assert sum(count.values()) == length
    primes = [p for p in range(2,x+1) if p%5 in (2,3) and list(factors(p)) == [p]]
    rows = {p:assigned.get(p,(N-2*pow(5,-1,p))%p) for p in primes}
    digest = sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()
    assert digest == certificate["rows_sha256"]
    return {"cutoff":x,"sites":length,"moves":len(certificate["moves"]),
            "eligible_prime_rows":len(primes),"individually_verified":count,
            "rows_sha256":digest}


if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    print(json.dumps(check(json.loads(parser.parse_args().certificate.read_text())),indent=2))
