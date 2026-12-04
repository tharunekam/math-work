"""Check the stored witnesses using integer arithmetic and Pocklington's theorem."""
from functools import lru_cache
from math import gcd, isqrt
import json
from pathlib import Path


def check(data, classes):
    proofs = data["certificates"]
    used = set()

    @lru_cache(None)
    def prime(p):
        used.add(str(p))
        cert = proofs[str(p)]
        if p < 100_000:
            assert cert == "trial" and p >= 2
            assert all(p % d for d in range(2, isqrt(p) + 1))
            return
        F = 1
        qs = set()
        for q, e, a in cert:
            assert 2 <= q < p and q not in qs and e >= 1
            qs.add(q)
            prime(q)
            F *= q**e
            assert 1 < a < p and pow(a, p-1, p) == 1
            assert gcd(pow(a, (p-1)//q, p) - 1, p) == 1
        assert (p-1) % F == 0 and F*F > p

    def fib(i):
        a,b = 0,1
        for _ in range(i):
            a,b = b,a+b
        return a

    rows = data["witnesses"]
    M = classes["modulus"]
    expected = {lower + (int(row["r"])+toggle*(M//2)-lower) % M
                for lower in data["thresholds"] for row in classes["classes"]
                for toggle in (0,1)}
    assert len(rows) == len(expected) and {row["n"] for row in rows} == expected
    for row in rows:
        n,p,s,t = (row[k] for k in ("n","p","s","t"))
        prime(p)
        assert n >= 5 and p % 2 == 1 and s >= 2 and t >= 2
        x,y = fib(s),fib(t)
        assert x % 2 or y % 2
        assert p+x+y*y == n
    assert used == set(proofs)
    return len(rows),len(used)

if __name__=="__main__":
    base = Path(__file__).resolve().parent
    counts = check(json.loads((base/"witnesses.json").read_text()),
                   json.loads((base/"../crt-search/classes.json").read_text()))
    print("verified_inputs=%d proven_primes_in_certificate_graph=%d" % counts)
