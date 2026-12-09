module
prelude
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
public import W154Prime53

@[expose] public section

namespace Level18Uniform

/-- A prime that is 2 modulo 53 sees 53 as a quadratic nonresidue.
Writing its half-exponent as 2^k d gives the indicated factor of a shifted power. -/
theorem reciprocity_seed {k d q : ℕ} (hq : q.Prime)
    (hshape : q = 2 ^ (k + 1) * d + 1) (hres : q % 53 = 2) :
    q ∣ 53 ^ (2 ^ k * d) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 53) := ⟨Unitary53Arithmetic.prime53⟩
  have hdouble : q = 2 * (2 ^ k * d) + 1 := by
    calc
      q = 2 ^ (k + 1) * d + 1 := hshape
      _ = 2 * (2 ^ k * d) + 1 := by rw [pow_succ]; ring
  have hodd : q ≠ 2 := by omega
  have hhalf : q / 2 = 2 ^ k * d := by omega
  have hresZ : (q : ℤ) % 53 = 2 := by exact_mod_cast hres
  have hsym : legendreSym q 53 = -1 := by
    calc
      legendreSym q 53 = legendreSym 53 (q : ℤ) :=
        legendreSym.quadratic_reciprocity_one_mod_four (p := 53) (q := q) (by decide) hodd
      _ = legendreSym 53 ((q : ℤ) % 53) := legendreSym.mod 53 q
      _ = legendreSym 53 2 := by rw [hresZ]
      _ = -1 := by
        rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight] <;> decide
  have hpower : (53 : ZMod q) ^ (2 ^ k * d) = -1 := by
    simpa only [hsym, hhalf, Int.cast_neg, Int.cast_one, Int.cast_ofNat] using
      (legendreSym.eq_pow q (53 : ℤ)).symm
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hpower, neg_add_cancel]

end Level18Uniform
