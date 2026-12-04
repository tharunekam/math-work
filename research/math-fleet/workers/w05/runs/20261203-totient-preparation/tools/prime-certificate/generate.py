#!/usr/bin/env python3
"""Generate a standalone Lean Lucas certificate for selected positive primes."""
import argparse
from pathlib import Path

SMALL = 1000
MAX_INPUT = 10**12


def factor(n):
    """Trial-factor the ordinary Python integer n; Lean rechecks every factor."""
    factors = []
    divisor = 2
    while divisor * divisor <= n:
        exponent = 0
        while n % divisor == 0:
            n //= divisor
            exponent += 1
        if exponent:
            factors.append((divisor, exponent))
        divisor = 3 if divisor == 2 else divisor + 2
    if n != 1:
        factors.append((n, 1))
    return factors


def generate(primes):
    source = Path(__file__).with_name("LucasTemplate.lean").read_text().rstrip()
    lines = [source, "", "namespace LucasCertificate", ""]
    emitted = set()

    def emit(p):
        if p in emitted:
            return
        if not 2 <= p <= MAX_INPUT:
            raise ValueError(f"expected an integer prime in [2,{MAX_INPUT}]")
        if factor(p) != [(p, 1)]:
            raise ValueError(f"composite candidate {p}")
        name = f"prime_{p}"
        if p <= SMALL:
            lines.extend([f"theorem {name} : Nat.Prime {p} := by norm_num", ""])
            emitted.add(p)
            return
        fs = factor(p - 1)
        for q, _ in fs:
            emit(q)
        a = 2
        while pow(a, p - 1, p) != 1 or any(pow(a, (p - 1) // q, p) == 1 for q, _ in fs):
            a += 1
        entries = ", ".join(f"({q}, {k})" for q, k in fs)
        lines.extend([f"theorem {name} : Nat.Prime {p} := by",
                      f"  apply ofFactors {p} ({a} : ZMod {p}) [{entries}]",
                      "  · decide", f"  · change ({a} : ZMod {p}) ^ {(p - 1)} = 1",
                      "    reduce_mod_char", "  ·"])
        for q, _ in fs:
            lines.extend([f"    refine ⟨prime_{q}, ?_, ?_⟩",
                          f"    · change ({a} : ZMod {p}) ^ {(p - 1) // q} ≠ 1",
                          "      reduce_mod_char", "      decide"])
        lines.extend(["    trivial", ""])
        emitted.add(p)

    for p in primes:
        emit(p)
    lines += ["end LucasCertificate", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("primes", nargs="+", type=int)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    try:
        result = generate(args.primes)
    except ValueError as exc:
        cli.error(str(exc))
    args.output.write_text(result)
