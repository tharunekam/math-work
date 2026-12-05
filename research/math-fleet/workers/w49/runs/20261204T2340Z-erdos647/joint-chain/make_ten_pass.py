"""Render the Lucas certificates and exact divisor counts for the ten-pass endpoint."""
import argparse
import gzip
import json
import math
from pathlib import Path

directory = Path(__file__).resolve().parent
result = json.loads((directory / "result.json").read_text())
with gzip.open(directory / "evidence.json.gz", "rt") as stream:
    evidence = json.load(stream)
row = result["best"]
assert row["n"] == 48352719949445137786560 and row["first_failure"] == 11
assert [s["tau"] for s in row["tests"]] == [2,4,4,6,4,8,8,8,6,12,16]
assert [s["k"] for s in row["tests"]] == list(range(1,12))
certs = evidence["prime_certificates"]
needed = set()
small = 20000


def include(p):
    if p in needed:
        return
    needed.add(p)
    if p > small:
        for q in certs[str(p)]["p_minus_one"]:
            include(int(q))


for test in row["tests"]:
    for p in test["factors"]:
        include(int(p))

out = ["""import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! A concrete endpoint for Erdős 647 passing the first ten tests.
The primality certificates below exhibit an element of full order modulo each
large prime. All modular powers are reduced using proofs of binary modular
exponentiation. The divisor counts follow from multiplicativity on coprime
prime powers. -/

open ArithmeticFunction.sigma

namespace W49.Erdos647TenPass

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- The index is a certified product of prime powers. Each distinct prime q
    in the product rules out the exponent (p−1)/q for this Lucas witness. -/
private inductive LucasFactors (p : ℕ) (a : ZMod p) : ℕ → Prop
  | one : LucasFactors p a 1
  | mul {q rest : ℕ} (e : ℕ) (hq : q.Prime) (hw : a ^ ((p - 1) / q) ≠ 1)
      (tail : LucasFactors p a rest) : LucasFactors p a (q ^ e * rest)

private theorem covers {p m : ℕ} {a : ZMod p} (fs : LucasFactors p a m)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ m) : a ^ ((p - 1) / r) ≠ 1 := by
  revert hd
  induction fs with
  | one => exact fun hd => (hr.not_dvd_one hd).elim
  | mul e hq hw tail ih =>
    intro hd
    rcases hr.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)
      exact hw
    · exact ih h

private theorem prime_of_witness {p : ℕ} {a : ZMod p} (ha : a ^ (p - 1) = 1)
    (fs : LucasFactors p a (p - 1)) : p.Prime :=
  lucas_primality p a ha (fun _ hq hd => covers fs hq hd)
"""]

for p in sorted(needed):
    out.append(f"private theorem primality_{p} : Nat.Prime {p} := by")
    if p <= small:
        out += ["  norm_num", ""]
        continue
    factors = [(int(q), e) for q, e in certs[str(p)]["p_minus_one"].items()]
    a = next(a for a in range(2, p) if pow(a, p-1, p) == 1
             and all(pow(a, (p-1)//q, p) != 1 for q, _ in factors))
    out += [f"  apply prime_of_witness (a := ({a} : ZMod {p}))",
            f"  · change ({a} : ZMod {p}) ^ {p-1} = 1",
            "    reduce_mod_char"]
    rest = p-1
    for i,(q,e) in enumerate(factors):
        rest //= q**e
        prefix = "  · " if i == 0 else "    "
        out += [f"{prefix}refine LucasFactors.mul (q := {q}) (rest := {rest}) {e} primality_{q} ?_ ?_",
                f"    · change ({a} : ZMod {p}) ^ {(p-1)//q} ≠ 1",
                "      reduce_mod_char", "      decide"]
    assert rest == 1
    out += ["    exact LucasFactors.one", ""]

out += ["""private theorem count_prime_power_mul {p e m c : ℕ} (hp : p.Prime)
    (hm : (p ^ e).Coprime m) (hc : σ 0 m = c) :
    σ 0 (p ^ e * m) = (e + 1) * c := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hm,
    ArithmeticFunction.sigma_zero_apply_prime_pow hp, hc]

/-- The endpoint with ten successful predecessor tests. -/
abbrev nearMiss : ℕ := 48352719949445137786560
"""]
for step in row["tests"]:
    k, tau = step["k"], step["tau"]
    fs = [(int(p), e) for p, e in step["factors"].items()]
    n = row["n"]-k
    assert math.prod(p**e for p,e in fs) == n
    assert math.prod(e+1 for _,e in fs) == tau
    out += [f"/-- Exact divisor count at offset {k}. -/", f"theorem offset_{k} : σ 0 (nearMiss - {k}) = {tau} := by"]
    for p,e in fs:
        n //= p**e
        tau //= e+1
        out += [f"  apply count_prime_power_mul (p := {p}) (e := {e}) (m := {n}) (c := {tau}) primality_{p} (by decide)"]
    assert n == tau == 1
    out += ["  simp", ""]

out += ["/-- Each of the first ten positive shifts meets the canonical budget. -/",
        "theorem ten_pass : ∀ k : ℕ, 1 ≤ k → k < 11 → σ 0 (nearMiss - k) ≤ k+2 := by",
        "  intro k lo hi", "  interval_cases k"]
for step in row["tests"][:-1]:
    k, tau = step["k"], step["tau"]
    assert tau <= k + 2
    out.append(f"  · rw [offset_{k}]")
    if tau != k+2:
        out.append("    decide")
out += ["", "/-- Shift eleven is the first strict divisor-budget failure at this endpoint. -/",
        "theorem first_failure_at_eleven :",
        "    (∀ k : ℕ, 1 ≤ k → k < 11 → σ 0 (nearMiss-k) ≤ k+2) ∧",
        "    11+2 < σ 0 (nearMiss-11) := by",
        "  refine ⟨ten_pass, ?_⟩", "  rw [offset_11]", "  decide", "",
        "#print axioms W49.Erdos647TenPass.offset_11",
        "#print axioms W49.Erdos647TenPass.ten_pass",
        "#print axioms W49.Erdos647TenPass.first_failure_at_eleven",
        "end W49.Erdos647TenPass", ""]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--output", type=Path, default=directory / "TenPass.lean")
parser.parse_args().output.write_text("\n".join(out))
