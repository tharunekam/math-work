"""Generate and independently verify a complete representation table for one A154258 n."""
import argparse
from functools import cache
from itertools import count
import json
from math import gcd, isqrt, prod
from pathlib import Path


FORMAT = "oeis-a154258-single-n-v1"
TRIAL_LIMIT = 10**11


def require(condition, message):
    if not condition:
        raise ValueError(message)


def first_divisor(x, limit):
    if x % 2 == 0 and x > 2:
        return 2
    for d in range(3, min(isqrt(x), limit) + 1, 2):
        if x % d == 0:
            return d
    return None


def ordered_pairs(n):
    """Enumerate every s,t >= 2 satisfying the Fibonacci parity and p >= 3."""
    limit = n - 4
    values = []
    index, a, b = 2, 1, 2
    while a <= limit:
        values.append((index, a))
        index, a, b = index + 1, b, a + b
    for s, a in values:
        for t, b in values:
            p = n - a - b*b
            if p < 3:
                break
            if a % 2 or b % 2:
                yield s, t, p


def generate(n):
    require(type(n) is int and n >= 5, "n must be an integer at least 5")
    rows = list(ordered_pairs(n))
    prime_proofs = {}
    classifications = {}

    def prove_prime(p):
        key = str(p)
        if key in prime_proofs:
            return
        if p <= TRIAL_LIMIT:
            require(p >= 2 and first_divisor(p, isqrt(p)) is None, f"composite {p}")
            prime_proofs[key] = {"method": "trial"}
            return
        # SymPy supplies factor candidates. The standalone verifier proves every leaf,
        # checks the full product p-1, and verifies every modular order condition.
        from sympy import factorint
        factors = {int(q): int(e) for q, e in factorint(p-1).items()}
        require(prod(q**e for q, e in factors.items()) == p-1, "incomplete p-1 factorization")
        witnesses = []
        for q, e in sorted(factors.items()):
            prove_prime(q)
            for a in range(2, p):
                if pow(a, p-1, p) == 1 and gcd(pow(a, (p-1)//q, p)-1, p) == 1:
                    witnesses.append([q, e, a])
                    break
            else:
                raise ValueError(f"no prime-order witness for {p}")
        prime_proofs[key] = {"method": "order", "witnesses": witnesses}

    def classify(p):
        d = first_divisor(p, isqrt(p) if p <= TRIAL_LIMIT else 10000)
        if d is not None:
            return d
        if p > TRIAL_LIMIT:
            from sympy import factorint, isprime
            if not isprime(p):
                factors = factorint(p)
                for divisor in factors:
                    d = int(divisor)
                    if 1 < d < p and p % d == 0:
                        return d
                raise ValueError(f"factor search incomplete for {p}")
        prove_prime(p)
        return 0

    for p in sorted({p for _, _, p in rows}):
        classifications[str(p)] = classify(p)
    cert = {"format": FORMAT, "n": n, "pairs": rows, "divisors": classifications,
            "prime_proofs": prime_proofs}
    # A multiplicity in the table can represent distinct ordered index pairs.
    return cert


@cache
def fibonacci_pair(i):
    """Fast doubling, initialized with F_0=0 and F_1=1."""
    if i == 0:
        return 0, 1
    a, b = fibonacci_pair(i//2)
    c, d = a*(2*b-a), a*a+b*b
    return (d, c+d) if i % 2 else (c, d)


def verify(cert):
    require(cert.get("format") == FORMAT, "unexpected certificate format")
    n = cert["n"]
    require(type(n) is int and n >= 5, "invalid n")

    # Independent enumeration uses oriented t then s, with each tight bound
    # computed from the remaining budget using fast doubling at each index.
    expected = {}
    for t in count(2):
        b = fibonacci_pair(t)[0]
        if b*b > n-4:
            break
        for s in count(2):
            a = fibonacci_pair(s)[0]
            if a > n-3-b*b:
                break
            if a % 2 or b % 2:
                expected[s,t] = n-a-b*b
    observed = {}
    for row in cert["pairs"]:
        require(len(row) == 3 and all(type(i) is int for i in row), "invalid row")
        s,t,p = row
        require((s,t) not in observed, "duplicate ordered pair")
        observed[s,t] = p
    require(expected == observed, "admissible pair table mismatch")
    values = cert["divisors"]
    proofs = cert["prime_proofs"]
    require(set(values) == {str(p) for p in expected.values()}, "residual set mismatch")

    @cache
    def check_prime(p):
        require(type(p) is int and p >= 2, "invalid prime")
        proof = proofs[str(p)]
        if proof.get("method") == "trial":
            # Check *all* positive divisors between 2 and sqrt(p), inclusive.
            require(all(p % d for d in range(2, isqrt(p)+1)), f"bad trial proof for {p}")
            return
        require(proof.get("method") == "order", "unknown primality method")
        entries = proof["witnesses"]
        qs = set()
        total = 1
        for q,e,a in entries:
            require(all(type(i) is int for i in (q,e,a)), "invalid proof integer")
            require(2 <= q < p and q not in qs and 1 <= e < p.bit_length()
                    and 1 < a < p, "invalid prime-order data")
            qs.add(q)
            check_prime(q)
            total *= q**e
            require((p-1) % q == 0 and pow(a,p-1,p) == 1 and
                    gcd(pow(a,(p-1)//q,p)-1,p) == 1, f"bad modular witness for {p}")
        require(total == p-1, f"incomplete order factorization for {p}")

    for p in set(expected.values()):
        d = values[str(p)]
        require(type(d) is int, "divisor must be integral")
        if d:
            require(1 < d < p and p % d == 0, f"invalid factor for {p}")
        else:
            require(p % 2 == 1 and p >= 3, "residual prime is not odd")
            check_prime(p)
    witnesses = [(p,s,t) for (s,t),p in sorted(expected.items()) if values[str(p)] == 0]
    return {"n": n, "admissible_pairs": len(expected), "distinct_residuals": len(values),
            "representations": len(witnesses), "first_witness": witnesses[0] if witnesses else None,
            "counterexample": not bool(witnesses)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    cmds = parser.add_subparsers(dest="command", required=True)
    make = cmds.add_parser("check")
    make.add_argument("n", type=int)
    make.add_argument("--save", type=Path, help="write the full independently checked certificate")
    read = cmds.add_parser("verify")
    read.add_argument("certificate", type=Path)
    args = parser.parse_args()
    if args.command == "check":
        cert = generate(args.n)
    else:
        cert = json.loads(args.certificate.read_text())
    result = verify(cert)
    if args.command == "check" and args.save:
        args.save.write_text(json.dumps(cert,separators=(",",":"))+"\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
