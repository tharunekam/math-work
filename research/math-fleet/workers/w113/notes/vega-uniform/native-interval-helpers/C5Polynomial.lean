import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VegaC00Sharp

/-- On a five-cycle, the expected number of selected edges is at least the
expected number of selected vertices minus two. The squarefree expansion
interpolates the 32 deterministic subsets. -/
theorem five_cycle_affine_lower (a b c d e : ℝ)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hc : 0≤c ∧ c≤1)
    (hd : 0≤d ∧ d≤1) (he : 0≤e ∧ e≤1) :
    0 ≤ (a*b+b*c+c*d+d*e+e*a) - (a+b+c+d+e) + 2 := by
  have ha0 := ha.1
  have ha1 : 0 ≤ 1-a := sub_nonneg.mpr ha.2
  have hb0 := hb.1
  have hb1 : 0 ≤ 1-b := sub_nonneg.mpr hb.2
  have hc0 := hc.1
  have hc1 : 0 ≤ 1-c := sub_nonneg.mpr hc.2
  have hd0 := hd.1
  have hd1 : 0 ≤ 1-d := sub_nonneg.mpr hd.2
  have he0 := he.1
  have he1 : 0 ≤ 1-e := sub_nonneg.mpr he.2
  have cert : (a*b+b*c+c*d+d*e+e*a) - (a+b+c+d+e) + 2 =
      2 * (1-a) * (1-b) * (1-c) * (1-d) * (1-e) +
      a * (1-b) * (1-c) * (1-d) * (1-e) +
      (1-a) * b * (1-c) * (1-d) * (1-e) +
      a * b * (1-c) * (1-d) * (1-e) +
      (1-a) * (1-b) * c * (1-d) * (1-e) +
      (1-a) * b * c * (1-d) * (1-e) +
      a * b * c * (1-d) * (1-e) +
      (1-a) * (1-b) * (1-c) * d * (1-e) +
      (1-a) * (1-b) * c * d * (1-e) +
      (1-a) * b * c * d * (1-e) +
      a * b * c * d * (1-e) +
      (1-a) * (1-b) * (1-c) * (1-d) * e +
      a * (1-b) * (1-c) * (1-d) * e +
      a * b * (1-c) * (1-d) * e +
      a * b * c * (1-d) * e +
      (1-a) * (1-b) * (1-c) * d * e +
      a * (1-b) * (1-c) * d * e +
      a * b * (1-c) * d * e +
      (1-a) * (1-b) * c * d * e +
      a * (1-b) * c * d * e +
      (1-a) * b * c * d * e +
      2 * a * b * c * d * e := by ring
  rw [cert]
  positivity

/-- Every half of the equally weighted five-cycle has unordered energy at least 1/50. -/
theorem balanced_cycle_half_lower (a b c d e : ℝ)
    (ha : 0≤a ∧ a≤1/5) (hb : 0≤b ∧ b≤1/5) (hc : 0≤c ∧ c≤1/5)
    (hd : 0≤d ∧ d≤1/5) (he : 0≤e ∧ e≤1/5) (hm : a+b+c+d+e=1/2) :
    1/50 ≤ a*b+b*c+c*d+d*e+e*a := by
  have scale (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1/5) : 0 ≤ 5*x ∧ 5*x ≤ 1 := by
    constructor <;> linarith [hx.1,hx.2]
  have hh := five_cycle_affine_lower (5*a) (5*b) (5*c) (5*d) (5*e)
    (scale a ha) (scale b hb) (scale c hc) (scale d hd) (scale e he)
  nlinarith only [hh,hm]

end VegaC00Sharp
#print axioms VegaC00Sharp.balanced_cycle_half_lower
