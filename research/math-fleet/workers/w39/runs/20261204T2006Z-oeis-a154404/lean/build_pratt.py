"""Build Lucas certificates for the exceptional residuals and a lower bound on the registered count."""

import argparse
import json
from pathlib import Path

def factor(value):
    factors = []
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            factors.append(divisor)
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value != 1:
        factors.append(value)
    return factors


def generator(p, prime_divisors):
    for g in range(2, p):
        if pow(g, p - 1, p) == 1 and all(pow(g, (p - 1) // q, p) != 1 for q in prime_divisors):
            return g
    raise ValueError(f"no Lucas witness for {p}")


def factor_tree(primes):
    pending = list(primes)
    facts = {}
    while pending:
        p = pending.pop()
        if p in facts:
            continue
        if p <= 50000:
            facts[p] = []
            continue
        factors = factor(p - 1)
        facts[p] = factors
        pending.extend(factors)
    return facts


def pow_chain(g, e, p):
    value = 1
    steps = []
    for bit in bin(e)[2:]:
        value = value * value * (g if bit == "1" else 1) % p
        steps.append(f"({'true' if bit == '1' else 'false'}, {value})")
    assert value == pow(g, e, p)
    return "[" + ", ".join(steps) + "]", value


def build(witness):
    n = witness["n"]
    reps = witness["representations"]
    facts = factor_tree([r["p"] for r in reps])
    lines = ["import FourUpper", "import PrattSteps", "", "namespace HouZengFour", "",
             "open HouZengCertificate HouZengPratt OMA.S_oeis_a154404", "",
             "set_option maxRecDepth 32768", "set_option maxHeartbeats 4000000", ""]
    for p, factors in sorted(facts.items()):
        if not factors:
            lines.append(f"private theorem prime{p} : Nat.Prime {p} := by norm_num")
            continue
        unique = sorted(set(factors))
        g = generator(p, unique)
        for q in [1, *unique]:
            exp = (p - 1) // q
            steps, value = pow_chain(g, exp, p)
            assert (value == 1) == (q == 1)
            lines.extend([f"private theorem power{p}_{q} : ({g} : ZMod {p}) ^ {exp} = ({value} : ℕ) := by",
                          f"  let steps : List (Bool × ℕ) := {steps}",
                          f"  exact chain_sound {p} {g} 0 1 steps (by simp) (by decide)", ""])
        product = str(factors[-1])
        for q in reversed(factors[:-1]):
            product = f"({q} * {product})"
        lines.extend([f"theorem prime{p} : Nat.Prime {p} := by",
                      f"  apply lucas_primality {p} ({g} : ZMod {p}) power{p}_1",
                      "  intro q hq hd", f"  change q ∣ {product} at hd"])
        rules = ["hq.dvd_mul"] + [f"Nat.prime_dvd_prime_iff_eq hq prime{q}" for q in unique]
        lines.extend(["  simp only [" + ", ".join(rules) + "] at hd",
                      "  rcases hd with " + " | ".join("h" for _ in factors)])
        for q in factors:
            lines.extend(["  · subst q", f"    change ({g} : ZMod {p}) ^ {(p - 1)//q} ≠ 1",
                          f"    rw [power{p}_{q}]", "    decide"])
        lines.append("")
    triples = "{" + ", ".join(f"({r['p']}, {r['s']}, {r['t']})" for r in reps) + "}"
    lines.extend([f"theorem count_ge : {len(reps)} ≤ a {n} := by",
                  f"  let hits : Finset (ℕ × ℕ × ℕ) := {triples}",
                  f"  have hc : hits.card = {len(reps)} := by decide",
                  "  unfold a", "  rw [← hc]", "  apply Finset.card_le_card",
                  "  intro x hx","  simp only [hits, Finset.mem_insert, Finset.mem_singleton] at hx",
                  "  rcases hx with " + " | ".join("rfl" for _ in reps)])
    for r in reps:
        p, s, t = (r[k] for k in ("p", "s", "t"))
        lines.extend([f"  · refine Finset.mem_filter.mpr ⟨?_, prime{p}, ?_, ?_⟩",
                      "    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by decide),",
                      "        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩,",
                      "          Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩⟩",
                      f"    · exact ⟨{(p-1)//2}, by decide⟩",
                      f"    · change {p} + Nat.fib {s} + catalan {t} = {n}",
                      "      rw [← Nat.fastFib_eq, ← catalanValue_eq]", "      decide"])
    lines.extend(["", f"theorem count_eq : a {n} = {len(reps)} :=",
                  "  le_antisymm HouZengRegression.count_le count_ge", "", "end HouZengFour", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    witness = next(w for w in json.loads(args.witnesses.read_text()) if w["n"] == 84946903395355)
    args.output.write_text(build(witness))
