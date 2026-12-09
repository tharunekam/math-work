import IntegralDiscriminant
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace BealCM.Integral

private theorem val_from_formula {q p : ℕ} (hq : q.Prime) (large : 5 < q)
    {d x z : ℤ} (hx : x ≠ 0) (hz : z ≠ 0)
    (formula : d = 2^12 * 3^6 * 5^5 * x^40 * z^(2*p)) :
    padicValInt q d = 40 * padicValInt q x + (2*p) * padicValInt q z := by
  haveI : Fact q.Prime := ⟨hq⟩
  have small {n : ℕ} (lo : 0 < n) (hi : n ≤ 5) : q.Coprime n :=
    hq.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd lo h; omega
  have fixed := ((((small (by decide : 0 < 2) (by decide)).pow_right 12).mul_right
    ((small (by decide : 0 < 3) (by decide)).pow_right 6))).mul_right
    ((small (by decide : 0 < 5) (by decide)).pow_right 5)
  have v0 := padicValNat.eq_zero_of_not_dvd (hq.coprime_iff_not_dvd.mp fixed)
  have hxn : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hzn : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have natForm : d.natAbs = 2^12 * 3^6 * 5^5 * x.natAbs^40 * z.natAbs^(2*p) := by
    rw [formula]
    simp [Int.natAbs_mul,Int.natAbs_pow]
  change padicValNat q d.natAbs = 40 * padicValNat q x.natAbs + (2*p) * padicValNat q z.natAbs
  rw [natForm, padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity), v0, padicValNat.pow, padicValNat.pow, zero_add]

/-- The only prime-supported summands away from 2,3,5 come from X and Z. -/
theorem discr_valuation {q p : ℕ} (hq : q.Prime) (large : 5 < q) {x y z : ℤ}
    (hx : x ≠ 0) (hz : z ≠ 0) (eqn : x^5+y^3=z^p) :
    padicValInt q (F x y).discr = 40 * padicValInt q x + (2*p) * padicValInt q z :=
  val_from_formula hq large hx hz (discr_integral_frey eqn)

/-- At a prime q≥7 dividing the output coordinate, the model-discriminant
valuation is an exact multiple of 2p. -/
theorem discr_valuation_at_output {q p : ℕ} (hq : q.Prime) (large : 5 < q) {x y z : ℤ}
    (hx : x ≠ 0) (hz : z ≠ 0) (cop : x.natAbs.Coprime z.natAbs)
    (eqn : x^5+y^3=z^p) (qz : q ∣ z.natAbs) :
    padicValInt q (F x y).discr = (2*p) * padicValInt q z := by
  have no := hq.coprime_iff_not_dvd.mp (cop.coprime_dvd_right qz).symm
  have vx : padicValInt q x = 0 := padicValNat.eq_zero_of_not_dvd no
  simp [discr_valuation hq large hx hz eqn,vx]

#print axioms discr_valuation
#print axioms discr_valuation_at_output
end BealCM.Integral
