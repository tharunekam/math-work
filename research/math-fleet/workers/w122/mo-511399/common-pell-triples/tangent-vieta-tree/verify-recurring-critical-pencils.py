"""Exact all-parameter obstructions for the two remaining Pell pencils."""
from concurrent.futures import ProcessPoolExecutor
import json

import sympy as sp

u, parameter = sp.symbols("u parameter")
PRIMES = {
    "AC": [7, 11, 47, 47, 7, 67, 23, 11, 11, 43, 19, 11],
    "BC": [17, 47, 13, 13, 23, 7, 7, 163, 17, 13, 43, 53],
}


def make_pencil(kind, n):
    """Use 4**n times each monic Pell polynomial to keep integer coefficients."""
    t = parameter
    m = 2*n + 1
    if kind == "AC":
        field = (u+1)*(u+t*t)
        p, q = sp.Integer(1), u+t
        for _ in range(n):
            p, q = (
                sp.expand(2*q + (2*u+1+t*t)*p),
                sp.expand((2*u+1+t*t)*q + 2*field*p),
            )
        norm = (1-t*t)**(2*n)*(t-1)**2
        assert sp.expand(q*q - field*p*p + norm*u) == 0
        c = sp.expand(u*u*(u+t*t)*p*p + norm*(1-u*u))
        critical = (
            (u-3)**2*(u+t*t)*(u+1)
            - (m*u-t)**2*(u-1)*(u*u-u-1)
        )
        derivative_factor = (u-3)*(u+t*t)*p + (m*u-t)*(u-1)*q
        assert sp.expand(
            (u*u-1)*sp.diff(c, u) - 2*u*c - u*p*derivative_factor
        ) == 0
    else:
        p_previous, p = sp.Integer(1), 4*u+1-3*t
        q_previous, q = sp.Integer(1), 4*u+3-t
        for _ in range(1, n):
            p_previous, p = p, sp.expand(
                2*(2*u+1-t)*p - (t+1)**2*p_previous
            )
            q_previous, q = q, sp.expand(
                2*(2*u+1-t)*q - (t+1)**2*q_previous
            )
        norm = (t+1)**(2*n+1)
        assert sp.expand((u-t)*q*q - (u+1)*p*p + norm) == 0
        c = sp.expand(u**3*p*p + norm*(1-u*u))
        critical = (
            (u-t)*(u-3)**2*(u+1)
            - m*m*u*u*(u-1)*(u*u-u-1)
        )
        derivative_factor = (u-3)*p + m*u*(u-1)*q
        assert sp.expand(
            (u*u-1)*sp.diff(c, u) - 2*u*c - u*u*p*derivative_factor
        ) == 0
    return (
        sp.Poly(c, u, domain=sp.QQ[t]),
        sp.Poly(critical, u, domain=sp.QQ[t]),
    )


def verify_pair(case):
    kind, n = case
    c, critical = make_pencil(kind, n)
    assert critical.LC() == -(2*n+1)**2
    # Division uses a fixed nonzero rational leading coefficient. It introduces
    # no exceptional value of the parameter.
    remainder = c.rem(critical).as_expr()
    remainder = sp.Poly(remainder, u, parameter).clear_denoms()[1].as_expr()
    resultant = sp.Poly(
        sp.resultant(remainder, critical.as_expr(), u), parameter
    ).clear_denoms()[1].primitive()[1]
    assert not resultant.is_zero

    if kind == "AC":
        exceptional = -2*n-1
        resultant = resultant.exquo(
            sp.Poly((parameter-exceptional)**2, parameter)
        ).primitive()[1]
        specialized = sp.Poly(c.as_expr().subs(parameter, exceptional), u)
        assert sp.gcd(specialized, specialized.diff()).degree() == 0
        assert specialized.degree() == 2*n+3
        assert resultant.degree() == 20*n+9
    else:
        assert resultant.degree() == 10*n+6

    prime = PRIMES[kind][n-1]
    assert sp.isprime(prime)
    assert int(resultant.LC()) % prime != 0
    coefficients = [int(coefficient) % prime for coefficient in resultant.all_coeffs()]
    for residue in range(prime):
        value = 0
        for coefficient in coefficients:
            value = (value*residue + coefficient) % prime
        assert value != 0, (kind, n, prime, residue)
    return {"pattern": kind, "n": n, "degree": 2*n+1, "prime": prime}


def main():
    cases = [(kind, n) for n in range(1, 13) for kind in ("AC", "BC")]
    with ProcessPoolExecutor(max_workers=2) as workers:
        results = list(workers.map(verify_pair, cases))
    assert len(results) == 24
    print(json.dumps({"verified_critical_pencils": results}))


if __name__ == "__main__":
    main()
