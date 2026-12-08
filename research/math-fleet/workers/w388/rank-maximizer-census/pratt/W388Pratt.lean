import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace W388.Pratt

/-- Least significant digit first. -/
def exponent : List Bool → ℕ
  | [] => 0
  | false :: rest => exponent rest * 2
  | true :: rest => exponent rest * 2 + 1

/-- Reduce after every squaring so the closed checks use integers of bounded size. -/
def residue (p a : ℕ) : List Bool → ℕ
  | [] => 1 % p
  | false :: rest => (residue p a rest ^ 2) % p
  | true :: rest => (residue p a rest ^ 2 * a) % p

theorem cast_residue (p a : ℕ) (bits : List Bool) :
    ((residue p a bits : ℕ) : ZMod p) = (a : ZMod p) ^ exponent bits := by
  induction bits with
  | nil => simp [residue, exponent, ZMod.natCast_mod]
  | cons bit rest ih =>
    cases bit <;>
      simp only [residue, exponent, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
        ih, pow_mul, pow_succ]

theorem power_one {p a n : ℕ} (bits : List Bool) (index : exponent bits = n)
    (checked : residue p a bits = 1) : (a : ZMod p) ^ n = 1 := by
  rw [← index, ← cast_residue, checked, Nat.cast_one]

theorem power_ne_one {p a n : ℕ} (bits : List Bool) (index : exponent bits = n)
    (checked : residue p a bits % p ≠ 1 % p) : (a : ZMod p) ^ n ≠ 1 := by
  intro h
  apply checked
  apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
  simpa only [cast_residue, index, Nat.cast_one] using h

/-- Every prime divisor has the stated property. -/
def OnPrimeDivisors (m : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m → P q

theorem on_power {p e : ℕ} {P : ℕ → Prop} (hp : p.Prime) (checked : P p) :
    OnPrimeDivisors (p ^ e) P := by
  intro q hq hd
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  exact heq.symm ▸ checked

theorem on_product {a b : ℕ} {P : ℕ → Prop}
    (ha : OnPrimeDivisors a P) (hb : OnPrimeDivisors b P) : OnPrimeDivisors (a*b) P := by
  intro q hq hdiv
  exact (hq.dvd_mul.mp hdiv).elim (ha q hq) (hb q hq)

#print axioms cast_residue
#print axioms power_one
#print axioms power_ne_one
#print axioms on_power
#print axioms on_product

end W388.Pratt
