"""Compare the exceptional-curve formula with direct finite-field evaluations."""
from math import gcd, prod
import json


def verify(p):
    m = p*p-1
    squares = {x*x % p for x in range(p)}
    d = next(x for x in range(2, p) if x not in squares)
    for index in range(p, p*p):
        c, e = index%p, index//p
        powers = [(1, 0)]
        x, y = c, e
        while (x,y) != (1,0):
            powers.append((x,y))
            x,y = (c*x+d*e*y)%p, (e*x+c*y)%p
        if len(powers) == m:
            break
    assert len(set(powers)) == m
    count = exceptional = covered = 0
    for u in range(1,m):
        if gcd(u,m) != 1:
            continue
        x,y = powers[u]
        trace, norm = 2*x % p, (x*x-d*y*y) % p
        denominator = trace*(trace*trace-4*norm) % p
        assert denominator != 0
        expected = (1 + norm*(1-trace+norm)*pow(denominator,-1,p)) % p
        factors = [(1-2*powers[(u*i) % m][0]) % p for i in range(m)]
        period = factors+factors
        evaluations = [prod(period[i:i+2*p-1]) % p for i in range(m)]
        actual = sum(evaluations)*pow(m,-1,p) % p
        assert expected == actual
        assert (actual == 0) == ((trace**3 - 5*norm*trace + norm + norm**2) % p == 0)
        count += 1
        exceptional += (actual == 0)
        covered += (not any(evaluations))
    return dict(q=p, generators=count, on_curve=exceptional, covers_all_nonzero=covered)


if __name__ == "__main__":
    print(json.dumps([verify(p) for p in (3,5,7,11,13,17,19,23,29)],indent=2))
