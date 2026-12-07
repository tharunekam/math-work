"""Verify outer digits and prime factorizations using the elementary single-prime Pocklington criterion."""
from pathlib import Path
from math import gcd, isqrt, prod
import json

def prime_from_cert(row):
    n, e, a = int(row["n"]), row["power_of_three"], row["base"]
    factor = 3 ** e
    assert e > 0 and n > 3 and 1 < a < n
    assert (n-1) % factor == 0 and factor*factor > n
    assert pow(a, n-1, n) == 1
    assert gcd(pow(a, (n-1)//3, n)-1, n) == 1
    return n

def verify(row):
    k = row["k"]
    seed = row["seed"]
    assert seed == sorted(set(seed))
    assert all(p >= 2 and all(p % j for j in range(2, isqrt(p)+1)) for p in seed)
    p, r = prime_from_cert(row["p"]), prime_from_cert(row["r"])
    assert max(seed) < p < r
    factors = [(s,1) for s in seed] + [(p,2),(r,1)]
    n = prod(x**e for x,e in factors)
    code = "".join(str(x) + str(e) for x,e in factors)
    assert str(n) == row["n"] and code == row["code"]
    assert (str(n) == code) == row["exactly_equal"]
    digits = len(code)
    assert digits == row["digits"] == len(str(n)) and digits >= 2*k
    assert n // 10**(digits-k) == int(code) // 10**(digits-k)
    assert n % 10**k == int(code) % 10**k
    return k, digits

if __name__ == "__main__":
    for row in json.loads(Path(__file__).with_name("boundary-examples.json").read_text()):
        print(*verify(row))
