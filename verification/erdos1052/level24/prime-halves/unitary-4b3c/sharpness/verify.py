"""Verify the explicit, closed prime-half examples using only standard-library integers."""

from functools import cache
from json import loads
from math import gcd, lcm, prod
from pathlib import Path

DATA = loads(Path(__file__).with_name("certificate.json").read_text())


@cache
def check_prime(p):
    if p == 2:
        return
    assert p > 2
    row = DATA["lucas"][str(p)]
    factors = row["factors"]
    assert factors and len({q for q, _ in factors}) == len(factors)
    assert all(2 <= q < p and e >= 1 for q, e in factors)
    assert prod(q**e for q, e in factors) == p - 1
    for q, _ in factors:
        check_prime(q)
    a = row["base"]
    assert pow(a, p - 1, p) == 1
    assert all(gcd(pow(a, (p - 1) // q, p) - 1, p) == 1 for q, _ in factors)


def check_sample(sample):
    p = sample["seed"]
    n = sample["minimum_closed_multiple"]
    support = dict(sample["factors"])
    assert prod(q**e for q, e in support.items()) == n
    assert all(e > 0 for e in support.values())
    assert len(support) == len(sample["factors"])
    for q in support:
        check_prime(q)
    assert n % p == 0 and n % 11 != 0 and p > 5 and p != 53 and p % 11 == 6
    half = p
    for _ in range(8):
        check_prime(half)
        assert half in support and n % half == 0
        half = (half + 1) // 2
    assert 1 < half and any(1 < q < half and half % q == 0 for q in support)
    assert n % half == 0
    generated = p
    for q in support:
        if q <= 5 or q == 53:
            continue
        successor = (q + 1) // 2
        factors = sample["successors"][str(q)]
        assert prod(r**e for r, e in factors) == successor
        assert all(r in support and e > 0 for r, e in factors)
        assert n % successor == 0
        generated = lcm(generated, successor)
    assert generated == n
    reached = {p}
    todo = [p]
    while todo:
        q = todo.pop()
        for r, _ in sample["successors"].get(str(q), []):
            if r not in reached:
                reached.add(r)
                todo.append(r)
    assert reached == set(support)
    squarefree_odd_outside_53 = all(e == 1 for q, e in support.items() if q not in (2, 53))
    print(f"seed={p}; v2(seed-1)={((p-1) & (1-p)).bit_length()-1}; eighth half={half}")
    print(f"minimum closed multiple={n}; distinct support size={len(support)}")
    print(f"odd part outside 53 is squarefree: {squarefree_odd_outside_53}")
    if squarefree_odd_outside_53:
        # Setting the exponent of 53 to at least two and adding twos cannot
        # introduce an additional ordinary prime whose half needs checking.
        multiple = lcm(n, 53**2)
        e2 = (multiple & -multiple).bit_length() - 1
        multiple *= 2 ** ((2 - e2) % 4)
        assert multiple % 11 != 0 and multiple % n == 0
        print(f"unique-53 multiple with v2 = 2 modulo 4: {multiple}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O, since verification uses assertions.")
    for sample in DATA["samples"]:
        check_sample(sample)
