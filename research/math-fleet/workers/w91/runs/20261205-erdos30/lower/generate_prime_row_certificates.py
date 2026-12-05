#!/usr/bin/env python3
"""Generate Lean checkpoint certificates for rows of the canonical W91 prime archive."""
import argparse
import hashlib
import json
import math
from pathlib import Path

ARCHIVE_SHA256 = "72f8c40943d35de4ef953ddf359a4bc1537956e5f21522383a6c394e6d9090b7"


def prime_factors(value):
    factors = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors[divisor] = factors.get(divisor, 0) + 1
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        factors[value] = factors.get(value, 0) + 1
    return factors


def checkpoints(p, t, n, exponent):
    a, b = 1, 0
    rows = []
    for bit in format(exponent, "b"):
        a, b = (a*a - n*b*b) % p, (2*a*b + t*b*b) % p
        if bit == "1":
            a, b = (-n*b) % p, (a+t*b) % p
        rows.append((bit == "1", a, b))
    return rows


def reference_value(p, t, n, exponent):
    def multiply(a, b):
        return tuple(sum(a[2*i+k] * b[2*k+j] for k in range(2)) % p
                     for i in range(2) for j in range(2))
    total = (1, 0, 0, 1)
    base = (0, -n % p, 1, t)
    while exponent:
        if exponent % 2:
            total = multiply(total, base)
        base = multiply(base, base)
        exponent //= 2
    return total[0], total[2]


def source(row, include_interval):
    p, t, n, direct = row
    if direct:
        raise ValueError(f"p={p} is a direct-gap row with gap {direct}")
    if p < 5 or prime_factors(p) != {p: 1}:
        raise ValueError(f"expected a prime order at p={p}")
    if (n*t*t - n*n - n - t) % p or not (t**3 - 5*n*t + n*n + n) % p:
        raise ValueError(f"failed scalar checks at p={p}")
    m = p*p-1
    factors = prime_factors(p-1)
    for d, exponent in prime_factors(p+1).items():
        factors[d] = factors.get(d, 0) + exponent
    primes = sorted(factors)
    assert math.prod(d**factors[d] for d in primes) == m
    module = f"PrimeRow{p}"
    lines = ["import CheckpointPowerCertificate", "import QuadraticRingCertificate",
             "import Mathlib.Tactic.NormNum.Prime"]
    if include_interval:
        lines.append("import CertifiedQuarticInterval")
    lines.extend(["", f"namespace W91.{module}", "", "open W91.CheckpointPowerCertificate", "",
                  f"private abbrev Q := QuadraticAlgebra (ZMod {p}) (-{n}) {t}",
                  "private def point (a b : ℕ) : Q := ⟨a,b⟩",
                  "private def x : Q := QuadraticAlgebra.omega", ""])
    goals = [m] + [m//d for d in primes]
    multiplication_steps = 0
    for target in goals:
        trace = checkpoints(p, t, n, target)
        multiplication_steps += len(trace)
        value = trace[-1][1:]
        if value != reference_value(p, t, n, target):
            raise ValueError(f"checkpoint and matrix computations disagree for p={p}, n={target}")
        if (value == (1, 0)) != (target == m):
            raise ValueError(f"failed order witness for p={p}, n={target}")
        lines.append(f"private def trace{target} : List (Bool × Q) := [")
        for i, (bit, a, b) in enumerate(trace):
            suffix = "]" if i == len(trace)-1 else ","
            lines.append(f"  ({str(bit).lower()},point {a} {b}){suffix}")
        lines.extend(["", f"private theorem power{target} : x^{target} = point {value[0]} {value[1]} :=",
                      f"  power_of_trace x trace{target} {target} (point {value[0]} {value[1]})",
                      "    (by decide) (by decide) (by decide)", ""])
    using = ",".join(str(d) for d in primes)
    multiplicity = "".join(f"if d = {d} then {factors[d]} else " for d in primes if factors[d] != 1) + "1"
    lines.extend(["set_option maxRecDepth 16000 in", "theorem order_certificate :", f"    W91.FiniteRingCertificate.checks",
                  f"      (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod {p}) (-{n}) {t}) {m} := by",
                  f"  let S : Finset ℕ := {{{using}}}",
                  f"  let e (d : ℕ) : ℕ := {multiplicity}",
                  f"  apply checks_of_factor_powers x {m} S e (by decide)",
                  "  · intro d hd", f"    change d ∈ ({{{using}}} : Finset ℕ) at hd",
                  "    simp only [Finset.mem_insert,Finset.mem_singleton] at hd",
                  "    rcases hd with " + "|".join("rfl" for _ in primes) + " <;> norm_num",
                  f"  · exact power{m}.trans (by decide)", "  · intro d hd",
                  f"    change d ∈ ({{{using}}} : Finset ℕ) at hd",
                  "    simp only [Finset.mem_insert,Finset.mem_singleton] at hd",
                  "    rcases hd with " + "|".join("rfl" for _ in primes)])
    for d in primes:
        target = m//d
        lines.extend([f"    · change x^{target} ≠ 1", f"      rw [power{target}]", "      decide"])
    lines.extend(["", "theorem scalar_conditions :", f"    let t : ZMod {p} := {t}",
                  f"    let n : ZMod {p} := {n}",
                  "    n*t^2-n^2-n-t = 0 ∧ t^3-5*n*t+n^2+n ≠ 0 := by decide", ""])
    if include_interval:
        endpoint = (p-1)**2-4
        lines.extend(["set_option maxRecDepth 16000 in", "theorem interval_bound :",
                      f"    {p} ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ({endpoint} : ℕ)) := by",
                      f"  let _ : Fact (Nat.Prime {p}) := ⟨by norm_num⟩",
                      f"  exact W91.CertifiedQuarticInterval.interval_of_prime_row {p} (by decide)",
                      f"    {t} {n} order_certificate scalar_conditions.1 scalar_conditions.2", ""])
    lines.append(f"end W91.{module}")
    return "\n".join(lines) + "\n", {"p": p, "m": m, "prime_divisors": primes,
           "power_traces": len(goals), "binary_steps": multiplication_steps}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("archive", type=Path)
    ap.add_argument("output", type=Path)
    rows = ap.add_mutually_exclusive_group(required=True)
    rows.add_argument("--prime", type=int, action="append", dest="primes")
    rows.add_argument("--primes-from", type=Path,
                      help="one prime per line, W91 q-degree pairs, or a JSON array of primes")
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--count", type=int)
    ap.add_argument("--with-interval", action="store_true",
                    help="include the downstream bound via CertifiedQuarticInterval")
    args = ap.parse_args()
    if args.offset < 0 or args.count is not None and args.count < 0:
        ap.error("offset and count must be nonnegative")
    raw = args.archive.read_bytes()
    if hashlib.sha256(raw).hexdigest() != ARCHIVE_SHA256:
        ap.error("the input archive differs from the canonical W91 archive")
    archive = {row[0]: row for row in json.loads(raw)}
    if args.primes_from:
        text = args.primes_from.read_text().strip()
        if text.startswith("["):
            requested = json.loads(text)
        else:
            requested = []
            for line in text.splitlines():
                fields = list(map(int, line.split()))
                if len(fields) == 1:
                    requested.append(fields[0])
                elif len(fields) == 2 and fields[1] >= 1:
                    if fields[1] == 1:
                        requested.append(fields[0])
                else:
                    ap.error("expected one prime or an order and field degree per line")
    else:
        requested = args.primes
    if not all(type(p) is int for p in requested):
        ap.error("expected integer prime orders")
    selected = list(dict.fromkeys(requested))[args.offset:]
    if args.count is not None:
        selected = selected[:args.count]
    args.output.mkdir(parents=True, exist_ok=True)
    for p in selected:
        if p not in archive:
            ap.error(f"no archived row for {p}")
        if archive[p][3] and args.primes_from:
            print(json.dumps({"p":p,"scope":"direct-gap row","gap":archive[p][3]}))
            continue
        lean, stats = source(archive[p], args.with_interval)
        target = args.output / f"PrimeRow{p}.lean"
        data = lean.encode()
        if target.exists() and target.read_bytes() != data:
            ap.error(f"existing output has different content: {target}")
        target.write_bytes(data)
        stats["source_sha256"] = hashlib.sha256(data).hexdigest()
        print(json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    main()
