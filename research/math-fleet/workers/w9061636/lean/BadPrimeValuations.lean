import IntegralValuations
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace BealCM.Integral

private theorem val_at_any_prime {q p : ℕ} (hq : q.Prime) {x y z : ℤ}
    (hx : x ≠ 0) (hz : z ≠ 0) (eqn : x^5+y^3=z^p) :
    padicValInt q (F x y).discr =
      padicValNat q (2^12*3^6*5^5) + 40 * padicValInt q x + (2*p) * padicValInt q z := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hxn := Int.natAbs_pos.mpr hx
  have hzn := Int.natAbs_pos.mpr hz
  have natForm : (F x y).discr.natAbs =
      2^12 * 3^6 * 5^5 * x.natAbs^40 * z.natAbs^(2*p) := by
    rw [discr_integral_frey eqn]
    simp [Int.natAbs_mul,Int.natAbs_pow]
  change padicValNat q (F x y).discr.natAbs =
    padicValNat q (2^12*3^6*5^5) + 40 * padicValNat q x.natAbs + (2*p) * padicValNat q z.natAbs
  rw [natForm,padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity),padicValNat.pow,padicValNat.pow]

/-- The three bad characteristics are exact arithmetic invariants of the
registered primitive triple with output prime to 30. -/
theorem discriminant_at_two_three_five {p : ℕ} {x y z : ℤ} (hx : x ≠ 0) (hz : z ≠ 0)
    (eqn : x^5+y^3=z^p) (odd : z % 2 = 1) (nz3 : ¬ (3 : ℤ) ∣ z) (nz5 : ¬ (5 : ℤ) ∣ z) :
    padicValInt 2 (F x y).discr = 12 + 40 * padicValInt 2 x ∧
    padicValInt 3 (F x y).discr = 6 + 40 * padicValInt 3 x ∧
    padicValInt 5 (F x y).discr = 5 + 40 * padicValInt 5 x := by
  have nz2 : ¬ (2 : ℤ) ∣ z := by omega
  have v2 : padicValNat 2 (2^12*3^6*5^5) = 12 := by decide
  have v3 : padicValNat 3 (2^12*3^6*5^5) = 6 := by decide
  have v5 : padicValNat 5 (2^12*3^6*5^5) = 5 := by decide
  refine ⟨?_,?_,?_⟩
  · simpa [v2,padicValInt.eq_zero_of_not_dvd nz2] using val_at_any_prime Nat.prime_two hx hz eqn
  · simpa [v3,padicValInt.eq_zero_of_not_dvd nz3] using val_at_any_prime Nat.prime_three hx hz eqn
  · simpa [v5,padicValInt.eq_zero_of_not_dvd nz5] using val_at_any_prime (by decide : Nat.Prime 5) hx hz eqn

private theorem val_pos_iff_divides {q : ℕ} (h : q ≠ 1) {x : ℤ} (hx : x ≠ 0) :
    0 < padicValInt q x ↔ (q : ℤ) ∣ x := by
  simpa [Nat.pos_iff_ne_zero, padicValInt.eq_zero_iff, h, hx]

/-- The original divisibility conclusion expressed in terms of the actual
integral Frey discriminant, with no change to its hypotheses. -/
theorem six_dvd_iff_model_valuations {p : ℕ} {x y z : ℤ} (hx : x ≠ 0) (hz : z ≠ 0)
    (eqn : x^5+y^3=z^p) (odd : z % 2 = 1) (nz3 : ¬ (3 : ℤ) ∣ z) (nz5 : ¬ (5 : ℤ) ∣ z) :
    (6 : ℤ) ∣ x ↔ 52 ≤ padicValInt 2 (F x y).discr ∧ 46 ≤ padicValInt 3 (F x y).discr := by
  obtain ⟨v₂,v₃,_⟩ := discriminant_at_two_three_five hx hz eqn odd nz3 nz5
  have d₂ := val_pos_iff_divides (by decide : 2 ≠ 1) hx
  have d₃ := val_pos_iff_divides (by decide : 3 ≠ 1) hx
  omega

#print axioms discriminant_at_two_three_five
#print axioms six_dvd_iff_model_valuations
end BealCM.Integral
