"""Verify simultaneous algebraic grids and their limits on the fixed 720 stripe."""
import json
import sys
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
from pathlib import Path

from stripe_720_closed import checked_rows


def primes_through(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = bytes((n - p*p)//p + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(100_000)
    here = Path(__file__).resolve().parent
    read = lambda name: json.loads((here / name).read_text())
    ordinary = read("stripe-720-density.json")["rows"]
    closed = read("stripe-720-closed-cells.json")
    hierarchy = read("stripe-720-hierarchy.json")
    fresh = read("stripe-720-first-fresh.json")
    tree = read("stripe-720-tree-density.json")
    cert = read("stripe-720-power-grids.json")
    rows = ordinary + [r for ext in closed["extensions"] for r in checked_rows(ext)]
    rows += hierarchy["extra_rows"] + [x["row"] for x in fresh["extensions"]]
    A, m = int(fresh["modulus"]), int(fresh["seed"])
    assert len(rows) == len({r[0] for r in rows}) == 1431
    assert A == 6 * prod(r[0] for r in rows) and m % 6 == 1
    primes = primes_through(100_000)
    for p, e, a, b, c, g in rows:
        assert not any(p % h == 0 for h in primes if h*h <= p)
        assert pow(g,e,p) == 1 and pow(g,a,p) == 2 and pow(g,b,p) == 3
        assert (m * pow(g,c,p) + 1) % p == 0
        assert c % gcd(e,gcd(a,720*b)) == 0  # each row is active on the stripe

    L = lcm(*(r[1] for r in rows))
    assert L == int(cert["period"]) and L % 4320 == 0
    assert L == prod(int(p)**a for p,a in cert["period_factorization"])
    qs = [int(p) for p,a in cert["period_factorization"] if int(p) != 2]
    assert all(p in primes for p in qs)
    # m' = m * 2^s * 3^(720v) on the ordinary CRT factors. For odd q,
    # minus one is a qth power. A nontrivial g^((p-1)/q) has order q.
    for q, count, misses, shift in cert["odd_twists"]:
        assert q in qs
        equations = [(a%q,720*b%q,c%q) for p,e,a,b,c,g in rows
                     if (p-1)%q == 0 and pow(g,(p-1)//q,p) != 1]
        def lost(s,v):
            return sum((a*s+b*v-c)%q != 0 for a,b,c in equations)
        assert len(equations) == count and lost(*shift) == misses
        assert min(lost(s,v) for s in range(q) for v in range(q)) == misses
    assert sorted(q for q,*_ in cert["odd_twists"]) == qs
    assert [q for q,n,h,sv in cert["odd_twists"] if h == 0] == [37,59]
    for s in range(4):
        for v in range(4):
            losses = 0
            for p,e,a,b,c,g in rows:
                residue = -pow(g,(a*s+720*b*v-c)%e,p) % p
                losses += pow(residue,(p-1)//gcd(4,p-1),p) != 1
            assert losses == cert["fourth_misses_by_horizontal_shift"][s]
    assert all(cert["fourth_misses_by_horizontal_shift"])

    row37 = next(r for r in rows if r[0] == 223)
    assert (223-1) % 37 == 0 and (223-1) % (37*37) != 0
    assert pow(2,37,223) == pow(3,720*37,223) == 1
    assert row37[4] % gcd(row37[1],gcd(row37[2],720*row37[3])) == 0
    only59 = [r for r in rows if r[1]%59 == 0]
    assert only59 == [[1181,1180,835,177,145,7]]
    assert L % (59*59) and 835 % 59
    for case in tree["cases"]:
        k,l = map(int,case["witness"][2:])
        if case["anchor"] == [1131,720]:
            k += 2*(L//121)
            l += 2*720*(L//121)
            assert [str(k),str(l)] == cert["repaired_witness"]
        assert [k % 4320,l % 4320] == case["anchor"]
        assert all((a*k+b*l-c)%e for p,e,a,b,c,g in rows)
    assert len(tree["cases"]) == 25

    # Independent degrees add their exact fraction of every old periodic set.
    degrees = [q for q in primes if 41<=q<=499 and q != 59]
    Q = prod(degrees)
    assert len(degrees) == 82 and str(Q) == cert["degree"]
    assert gcd(Q,2*L) == 1 and pow(m,2*L,A) == 1
    root = pow(m,pow(Q,-1,2*L),A)
    assert pow(root,Q,A) == m and gcd(root,6) == 1
    assert sha256(str(root).encode()).hexdigest() == cert["root_decimal_sha256"]
    gain = 1 - prod((1-Fraction(1,q*q) for q in degrees),start=Fraction(1))
    assert str(gain) == cert["gain_on_each_uncovered_cell"]
    # Outward rounding of the union bound for the unattached primary periods.
    scale = 10**12
    primary = sum((scale+q*q-1)//(q*q) for q in primes if q>=41 and q!=59)
    tail = (scale+100_000-1)//100_000
    retained = Fraction(3421,3422) * (1-Fraction(primary+tail,scale))
    assert primary+tail == 5187698417
    assert retained == Fraction(3403252883715443,3422000000000000)
    print("Checked 1431 active prime phases and 25 actual holes.")
    print("Possible odd degrees dividing the table period after translation: 37, 59.")
    print("Relative density gained in each old hole by 82 simultaneous power grids:",float(gain))
    print("Universal lower bound on relative density remaining after all power grids:",float(retained))


if __name__ == "__main__":
    main()
