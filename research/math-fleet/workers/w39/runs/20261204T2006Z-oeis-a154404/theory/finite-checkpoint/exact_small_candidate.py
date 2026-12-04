"""Compute the registered count exactly below the Sorenson–Webster twelve-base bound."""

import argparse
import json
from pathlib import Path

from first_joint_wheel import terms


BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
LIMIT = 318665857834031151167461


def prime(n):
    assert n < LIMIT
    if n < 2:
        return False
    if n in BASES:
        return True
    if any(n % b == 0 for b in BASES):
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for b in BASES:
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(1, s):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def count(n):
    assert 4 < n < LIMIT
    fib, cats = terms(n)
    reps = []
    for s, f in enumerate(fib, 2):
        for t, c in enumerate(cats, 1):
            p = n - f - c
            if p >= 3 and p % 2 and prime(p):
                reps.append({"s": s, "t": t, "p": str(p), "F": str(f), "C": str(c)})
    return {"n": str(n), "a(n)": len(reps), "representations": reps,
            "primality_method": "Sorenson-Webster theorem 1.1, arXiv:1509.00864, twelve strong prime bases",
            "fibonacci_terms": len(fib), "catalan_terms": len(cats)}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("n", type=int)
    ap.add_argument("--output", type=Path)
    args = ap.parse_args()
    value = json.dumps(count(args.n), indent=2) + "\n"
    if args.output:
        args.output.write_text(value)
    print(value)
