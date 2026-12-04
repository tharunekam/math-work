"""Check one A154258 candidate. Only a complete, in-domain factor table emits Lean on stdout."""
import argparse
from math import isqrt
from pathlib import Path
import sys


def factor_or_prime(r):
    """For odd r >= 3, return a proper divisor, or None after exact trial division."""
    return next((d for d in range(3, isqrt(r) + 1, 2) if r % d == 0), None)


def inspect_candidate(n):
    if n < 0:
        raise ValueError("candidate must be a natural number")
    fib = [0, 1]
    while fib[-1] <= n:
        fib.append(fib[-1] + fib[-2])
    S = len(fib) - 1
    T = next(i for i, value in enumerate(fib) if value * value > n)
    table = [[0] * T for _ in range(S)]
    for s in range(2, S):
        for t in range(2, T):
            if not (fib[s] % 2 or fib[t] % 2):
                continue
            r = n - fib[s] - fib[t] ** 2
            if r < 3 or r % 2 == 0:
                continue
            d = factor_or_prime(r)
            if d is None:
                return (r, s, t), None
            if not (2 <= d < r and r % d == 0):
                raise ArithmeticError(f"invalid divisor for residual {r}")
            table[s][t] = d
    return None, (S, T, table)


def generate(n):
    if n < 5:
        raise ValueError(f"{n} is outside the universal claim, which begins at 5")
    witness, certificate = inspect_candidate(n)
    if witness is not None:
        p, s, t = witness
        raise ValueError(f"{n} is represented: p={p}, s={s}, t={t}")
    S, T, table = certificate
    source = Path(__file__).with_name("FiniteCertificate.lean").read_text()
    namespace = "A154258.FiniteCertificate"
    start = source.index(f"namespace {namespace}")
    end = source.index(f"end {namespace}", start) + len(f"end {namespace}")
    return f"""import OMAStatements.S_oeis_a154258

{source[start:end]}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def factorTable : List (List ℕ) := {table}

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a154258.main) := by
  apply A154258.FiniteCertificate.refutes_of_certificate
    (n := {n}) (S := {S}) (T := {T}) (table := factorTable)
  · decide
  · decide
  · decide
  · unfold A154258.FiniteCertificate.Valid
    decide
"""


def self_test():
    assert inspect_candidate(4) == (None, (5, 4, [[0] * 4 for _ in range(5)]))
    assert inspect_candidate(5)[0] == (3, 2, 2)
    assert [factor_or_prime(r) for r in (3, 9, 25, 49, 97)] == [None, 3, 5, 7, None]
    for n, reason in [(4, "outside"), (5, "p=3, s=2, t=2"), (33068, "represented"),
                      (5368510, "represented")]:
        try:
            generate(n)
        except ValueError as error:
            assert reason in str(error)
            print(error)
        else:
            raise AssertionError(f"unexpected disproof generated for {n}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--candidate", type=int, metavar="N")
    choice.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        try:
            source = generate(args.candidate)
        except ValueError as error:
            print(error, file=sys.stderr)
            raise SystemExit(1)
        sys.stdout.write(source)
