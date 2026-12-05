"""Render one Lean proof per dyadic level from the verified integer certificate."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def literal(values):
    return "[" + ", ".join(map(str, values)) + "]"


def emit_level(certificate, level, output):
    rows = [row for row in certificate["rows"] if row["k"] == level]
    primes = sorted({p for row in rows for path in row["paths"] for p in path}
                    | {row["terminal"] for row in rows})
    namespace = f"Unitary53OddLevel{level}"
    lines = ["import Unitary53OddPaths", "",
             f"/-! Odd-cofactor obstructions at dyadic level {level} of the exponent of 53. -/",
             f"namespace {namespace}", "", "open Unitary53OddPaths", ""]
    printed = set()

    def prime_term(p):
        return f"prime_{p}" if p >= 30000 else f"(by norm_num : Nat.Prime {p})"

    def emit_prime(p):
        if p < 30000 or p in printed:
            return
        node = certificate["lucas"][str(p)]
        factors = node["factors"]
        for q, _ in factors:
            emit_prime(q)
        printed.add(p)
        pairs = literal(f"({q}, {a})" for q, a in factors)
        lines.extend([f"private theorem prime_{p} : Nat.Prime {p} :=",
                      f"  Repeated53Levels.prime_of_lucas {p} {node['g']} {len(format(p, 'x'))} {pairs}",
                      "    (by norm_num) (by norm_num) (by decide +kernel)",
                      "    (by",
                      "      intro x hx",
                      "      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx",
                      "      rcases hx with " + " | ".join("rfl" for _ in factors)])
        lines.extend("      · exact " + prime_term(q) for q, _ in factors)
        lines[-1] += ")"
        lines.extend(["    (by decide +kernel) (by decide +kernel)", ""])

    for p in primes:
        emit_prime(p)
    lines.extend(["private def ordinaryPrimes : List ℕ :=", "  " + literal(primes), "",
                  "private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by",
                  "  intro p hp",
                  "  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp",
                  "  rcases hp with " + " | ".join("rfl" for _ in primes)])
    lines.extend(f"  · exact ⟨{prime_term(p)}, by decide, by decide⟩" for p in primes)
    power = 2**level
    divisors = literal(row["d"] for row in rows)
    lines.extend(["", "/-- Each listed divisor of the odd part would force another repeated odd prime. -/",
                  "theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)",
                  "    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :",
                  f"    ∀ d ∈ ({divisors} : List ℕ),",
                  f"      n.factorization 53 % (2*({power}*d)) ≠ {power}*d := by",
                  "  intro d member",
                  "  simp only [List.mem_cons, List.not_mem_nil, or_false] at member",
                  "  rcases member with " + " | ".join("rfl" for _ in rows)])
    for row in rows:
        q, d, r = row["seed"], row["d"], row["terminal"]
        paths = row["paths"]
        p = paths[0][-1]
        if len(paths) == 1:
            lines.extend([f"  · apply square_path h unique ordinary (q := {q}) (p := {p}) (r := {r})",
                          f"      {literal(paths[0][1:])} (by decide) (by decide) (by decide +kernel) (by decide)"])
        else:
            s = paths[1][-1]
            lines.extend([f"  · apply meeting_paths h unique ordinary (q := {q}) (p := {p}) (s := {s}) (r := {r})",
                          f"      {literal(paths[0][1:])} {literal(paths[1][1:])}"
                          " (by decide) (by decide) (by decide +kernel) (by decide +kernel)",
                          "      (by decide) (by decide) (by decide)"])
        fuel = len(format(power*d, "x"))
        lines.extend([f"    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 ({power}*{d}) {q} {fuel}",
                      "      (by norm_num) (by norm_num) (by decide +kernel)"])
    lines.extend(["", f"end {namespace}", ""])
    (output / f"{namespace}.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=HERE.parent)
    args = parser.parse_args()
    data = json.loads((HERE / "certificate.json").read_text())
    for k in sorted({r["k"] for r in data["rows"]}):
        emit_level(data, k, args.output)
