#!/usr/bin/env python3
"""Emit standalone Lean equalities for Nat.choose with a small lower argument.

Usage: python3 generate.py [--audit] N K [N K ...] > Certificate.lean
Python proposes each numeral. The Lean kernel checks it by reducing a
descending factorial and K!, both of which recurse on K alone.
"""

import argparse
import math
import sys


def generate(pairs: list[tuple[int, int]], *, audit: bool = False) -> str:
    lines = ["import Mathlib.Data.Nat.Choose.Basic", "", "namespace BinomialCertificate", ""]
    distinct = list(dict.fromkeys(pairs))
    for n, k in distinct:
        if not all(type(x) is int and x >= 0 for x in (n, k)):
            raise ValueError("N and K must be natural numbers")
        name = f"choose_{n}_{k}"
        value = math.comb(n, k)
        lines.extend([
            f"theorem {name} : Nat.choose {n} {k} = {value} :=",
            f"  (Nat.choose_eq_descFactorial_div_factorial {n} {k}).trans rfl",
            "",
        ])
    lines.append("end BinomialCertificate")
    if audit:
        lines.append("")
        lines.extend(f"#print axioms _root_.BinomialCertificate.choose_{n}_{k}"
                     for n, k in distinct)
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true",
                        help="append local-only #print axioms queries")
    parser.add_argument("values", type=int, nargs="+", metavar="N_OR_K")
    args = parser.parse_args()
    if len(args.values) % 2 or any(x < 0 for x in args.values):
        parser.error("provide one or more pairs of nonnegative integers N K")
    pairs = list(zip(args.values[::2], args.values[1::2]))
    sys.stdout.write(generate(pairs, audit=args.audit))


if __name__ == "__main__":
    main()
