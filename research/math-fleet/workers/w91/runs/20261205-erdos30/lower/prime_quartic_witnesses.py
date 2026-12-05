"""Construct and independently verify a Bose witness for each residual odd prime.

Input is a JSON list of odd primes (or an object with 'residual_primes').
Output rows are [p,t,n,0] for the primitive quartic, or [p,t,n,maxgap]
when the full cyclic trace-one ruler was enumerated as a fallback.
"""
import json
import sys
from math import isqrt


def prime_divisors(n):
    factors = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors.append(n)
    return factors


def sqrt_mod(a, p, nonresidue):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p-1)//2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p+1)//4, p)
    odd, s = p-1, 0
    while odd % 2 == 0:
        odd //= 2
        s += 1
    root = pow(a, (odd+1)//2, p)
    value = pow(a, odd, p)
    unity = pow(nonresidue, odd, p)
    while value != 1:
        j, term = 0, value
        while term != 1:
            j += 1
            term = term*term % p
        assert j < s
        factor = pow(unity, 1 << (s-j-1), p)
        root = root*factor % p
        unity = factor*factor % p
        value = value*unity % p
        s = j
    assert root*root % p == a
    return root


def generator_power(t, n, p, exponent):
    # Basis 1, X with X² = tX − n.
    a, b = 1, 0
    c, d = 0, 1
    while exponent:
        if exponent & 1:
            a, b = (a*c - n*b*d) % p, (a*d + b*c + t*b*d) % p
        c, d = (c*c - n*d*d) % p, (2*c*d + t*d*d) % p
        exponent //= 2
    return a, b


def primitive(t,n,p,factors):
    if n == 0 or pow((t*t-4*n) % p, (p-1)//2, p) != p-1:
        return False
    m = p*p-1
    return all(generator_power(t,n,p,m//d) != (1,0) for d in factors)


def direct_gap(t,n,p):
    marks = []
    a,b = 1,0
    m = p*p-1
    for i in range(m):
        if (2*a+t*b) % p == 1:
            marks.append(i)
        a,b = (-n*b) % p,(a+t*b) % p
    assert (a,b) == (1,0) and len(marks) == p
    return max(y-x-1 for x,y in zip(marks,marks[1:]+[marks[0]+m]))


def verifies(row):
    p,t,n,gap = row
    if p < 5 or prime_divisors(p) != [p] or not (0 <= t < p and 0 < n < p):
        return False
    factors = sorted(set(prime_divisors(p-1)+prime_divisors(p+1)))
    if not primitive(t,n,p,factors):
        return False
    if gap:
        return gap == direct_gap(t,n,p) and gap >= 2*p+2
    return (n*t*t-n*n-n-t) % p == 0 and (t**3-5*n*t+n+n*n) % p != 0


def witness(p):
    factors = sorted(set(prime_divisors(p-1)+prime_divisors(p+1)))
    nonresidue = 2
    while pow(nonresidue, (p-1)//2, p) != p-1:
        nonresidue += 1
    for t in range(p):
        c = (t*t-1) % p
        root = sqrt_mod(c*c-4*t,p,nonresidue)
        if root is None:
            continue
        for sign in (1,-1):
            n = (c+sign*root)*((p+1)//2) % p
            if (t**3-5*n*t+n+n*n) % p and primitive(t,n,p,factors):
                return [p,t,n,0]
    # Some tiny fields miss the sufficient quartic but admit a longer empty arc.
    if p > 256:
        raise ValueError("no primitive quartic witness for "+str(p))
    for t in range(p):
        for n in range(1,p):
            if primitive(t,n,p,factors):
                g = direct_gap(t,n,p)
                if g >= 2*p+2:
                    return [p,t,n,g]
    raise ValueError("no full Bose witness for "+str(p))


if __name__ == "__main__":
    payload = json.load(sys.stdin)
    if isinstance(payload, dict):
        payload = payload["residual_primes"]
    assert len(payload)==len(set(payload))
    rows = [witness(p) for p in sorted(payload)]
    assert all(verifies(row) for row in rows)
    print(json.dumps(rows,separators=(",",":")))
