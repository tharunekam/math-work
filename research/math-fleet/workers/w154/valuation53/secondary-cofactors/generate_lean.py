"""Render one Lean proof per dyadic level from the verified integer certificate."""
import argparse
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def literal(values):
    return "[" + ", ".join(map(str, values)) + "]"


def emit_level(certificate, level, output):
    rows = [row for row in certificate["rows"] if (row["d"] == 1 if level is None else row["k"] == level and row["d"] != 1)]
    primes = sorted({p for row in rows for path in row["paths"] for p in path}
                    | {row["terminal"] for row in rows})
    namespace = "UnitarySecondaryPureLevels" if level is None else f"UnitarySecondaryOddLevel{level}"
    lines = ["import UnitarySecondaryOddPaths", "",
             ("/-! Pure dyadic obstructions for the second exponent. -/" if level is None else f"/-! Odd-cofactor obstructions at dyadic level {level} of the second exponent. -/"),
             f"namespace {namespace}", "", "open UnitarySecondaryOddPaths", ""]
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
                  "private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ≠ 970157363036161 := by",
                  "  intro p hp",
                  "  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp",
                  "  rcases hp with " + " | ".join("rfl" for _ in primes)])
    lines.extend(f"  · exact ⟨{prime_term(p)}, by decide, by decide, by decide⟩" for p in primes)
    power = 2**level if level is not None else None
    divisors = literal((row["k"] if level is None else row["d"]) for row in rows)
    lines.extend(["", ("/-- Every listed dyadic level would force a third repeated odd prime. -/" if level is None else "/-- Each listed divisor of the odd part would force a third repeated odd prime. -/"),
                  "theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)",
                  "    (qn : 970157363036161 ∣ n)",
                  "    (cover : ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n → p = 53 ∨ p = 970157363036161) :",
                  f"    ∀ d ∈ ({divisors} : List ℕ),",
                  ("      n.factorization 970157363036161 % (2*2^d) ≠ 2^d := by" if level is None else f"      n.factorization 970157363036161 % (2*({power}*d)) ≠ {power}*d := by"),
                  "  intro d member",
                  "  simp only [List.mem_cons, List.not_mem_nil, or_false] at member",
                  "  rcases member with " + " | ".join("rfl" for _ in rows)])
    for row in rows:
        q, d, r = row["seed"], row["d"], row["terminal"]
        power = 2**row["k"]
        exponent = f"2^{row['k']}" if level is None else f"{power}*{d}"
        fuel = len(format(power*d, "x"))
        paths = row["paths"]
        p = paths[0][-1]
        if len(paths) == 1:
            lines.extend([f"  · exact square_path_cert h qn cover ordinary (m := {exponent}) (fuel := {fuel}) (q := {q}) (p := {p}) (r := {r})",
                          f"      {literal(paths[0][1:])} (by decide) (by decide) (by decide +kernel) (by decide)"])
        else:
            s = paths[1][-1]
            lines.extend([f"  · exact meeting_paths_cert h qn cover ordinary (m := {exponent}) (fuel := {fuel}) (q := {q}) (p := {p}) (s := {s}) (r := {r})",
                          f"      {literal(paths[0][1:])} {literal(paths[1][1:])}"
                          " (by decide) (by decide) (by decide +kernel) (by decide +kernel)",
                          "      (by decide) (by decide) (by decide)"])
        lines.append("      (by decide +kernel) (by decide) (by decide +kernel)")
    lines.extend(["", f"end {namespace}", ""])
    (output / f"{namespace}.lean").write_text("\n".join(lines))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=HERE.parent)
    args = parser.parse_args()
    data = json.loads((HERE / "certificate.json").read_text())
    for k in [None] + sorted({r["k"] for r in data["rows"] if r["d"] != 1}):
        emit_level(data, k, args.output)
