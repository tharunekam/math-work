#!/usr/bin/env python3
"""Generate transparent Lean certificates for totients of factored integers.

Input is a JSON list of objects with keys name and factors.  Each factors item
is [base, positive_exponent].  The Lean kernel, not this Python program,
checks every primality, coprimality, multiplication, and totient equality.
This utility does not select or search any mathematical target.
"""

import argparse
import json
import re
from pathlib import Path


def generate(records, prime_namespace=None):
    if prime_namespace is not None and not re.fullmatch(
            r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", prime_namespace):
        raise ValueError("Prime namespace must be a safe dotted Lean identifier")
    lines = ["import Mathlib", "", "namespace TotientCertificate", ""]
    seen = set()
    for record in records:
        name = record["name"]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or name in seen:
            raise ValueError("Names must be distinct safe Lean identifiers")
        seen.add(name)
        factors = record["factors"]
        if not isinstance(factors, list):
            raise ValueError("Factors must be a list")
        if any(not isinstance(x, list) or len(x) != 2 or
               type(x[0]) is not int or type(x[1]) is not int or
               x[0] < 2 or x[1] < 1 for x in factors):
            raise ValueError("Each factor must have integer base >= 2 and exponent >= 1")
        bases = [p for p, _ in factors]
        if len(set(bases)) != len(bases):
            raise ValueError("Combine repeated prime bases before generation")
        product = 1
        claimed_totient = 1
        for p, exponent in factors:
            product *= p ** exponent
            claimed_totient *= p ** (exponent - 1) * (p - 1)
        lines.append(f"theorem «{name}» : Nat.totient {product} = {claimed_totient} := by")
        if not factors:
            lines.extend(["  exact Nat.totient_one", ""])
            continue
        remainder = 1
        remainder_phi = 1
        lines.append("  have h0 : Nat.totient 1 = 1 := Nat.totient_one")
        for j, (p, exponent) in enumerate(reversed(factors), 1):
            power = p ** exponent
            power_phi = p ** (exponent - 1) * (p - 1)
            total = power * remainder
            total_phi = power_phi * remainder_phi
            lines.extend([
                f"  have hp{j} : Nat.Prime {p} := " +
                (f"{prime_namespace}.prime_{p}" if prime_namespace else "by norm_num"),
                f"  have hf{j} : Nat.totient {power} = {power_phi} := by",
                f"    simpa using Nat.totient_prime_pow_succ hp{j} {exponent - 1}",
                f"  have h{j} : Nat.totient {total} = {total_phi} := by",
                f"    calc",
                f"      Nat.totient {total} = Nat.totient ({power} * {remainder}) := by norm_num",
                f"      _ = Nat.totient {power} * Nat.totient {remainder} :=",
                f"        Nat.totient_mul (by norm_num [Nat.Coprime])",
                f"      _ = {total_phi} := by rw [hf{j}, h{j-1}]",
            ])
            remainder = total
            remainder_phi = total_phi
        lines.extend([f"  exact h{len(factors)}", ""])
    lines.extend(["end TotientCertificate", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--prime-namespace", help="Use already checked <namespace>.prime_<p> lemmas")
    args = parser.parse_args()
    records = json.loads(args.input.read_text())
    if not isinstance(records, list):
        raise ValueError("Input must be a list")
    args.output.write_text(generate(records, args.prime_namespace))


if __name__ == "__main__":
    main()
