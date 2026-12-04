"""Independent finite controls for the W53 digit/run and modular paper proofs."""
import hashlib
import itertools
import json
from pathlib import Path


def digits(n):
    positions = []
    while n:
        n, d = divmod(n, 10)
        positions.append(d)
    return positions


def diff(n):
    ds = digits(n)
    return sum(abs(b-a)*10**i for i, (a,b) in enumerate(zip(ds, ds[1:])))


def padded(n):
    ds = [0, *digits(n), 0]
    return sum(abs(b-a)*10**i for i, (a,b) in enumerate(zip(ds, ds[1:])))


def triangle(n):
    return n*(n+1)//2


def fixed_output():
    for k in range(1, 5001):
        m = triangle(k)
        q = diff(m)
        ell = len(digits(q))
        ds = digits(m)
        a = ds[-1]
        assert all(d == a for d in ds[ell:])
        t = m % 10**ell
        s, e = divmod(len(ds), 3)
        u = 8*a*10**e
        c = 8*(9*t-a*10**ell)+9
        assert c % 8 == 1
        assert (u*3*(2*k+1))**2 == (u*10**s)**3+u*u*c
    return 5000


def strong():
    tests = 0
    for coeffs in itertools.product((2,4,8), repeat=3):
        coeffs = (*coeffs,2)
        for step in (4,5,7):
            powers = [10**(step*3**i) for i in range(len(coeffs))]
            n = sum(a*x for a,x in zip(coeffs,powers))
            m = triangle(n)
            blocks = [(a//2, x) for a,x in zip(coeffs, powers)]
            blocks += [(a*a//2, x*x) for a,x in zip(coeffs, powers)]
            blocks += [(a*b,x*y) for (a,x),(b,y) in itertools.combinations(zip(coeffs,powers),2)]
            assert m == sum(a*x for a,x in blocks)
            assert 10*diff(m) == sum(padded(a)*x for a,x in blocks) - 20*powers[-1]**2
            tests += 1
    for q in range(1,202,2):
        counts = {2:q,4:2,8:q-1}
        total = sum(n*(padded(a//2)+padded(a*a//2)) + (n*(n-1)//2)*padded(a*a) for a,n in counts.items())
        total += sum(n*m*padded(a*b) for (a,n),(b,m) in itertools.combinations(counts.items(),2))
        assert total-20 == 5*q*(98*q+15)
    return tests, 101


def shifted():
    tests = 0
    for n in range(1,111):
        for d in range(10):
            m = n
            for k in range(7):
                m = d+10*m
                assert diff(m) == 10**k*(abs(n%10-d)+10*diff(n))
                tests += 1
    return tests


if __name__ == "__main__":
    b,c=strong()
    print(json.dumps(dict(fixed_output_reconstructions=fixed_output(), decimal_shift_cases=shifted(), modular_block_constructions=b, exact_count_polynomials=c, status="all finite exact controls passed", program_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()), indent=2))
