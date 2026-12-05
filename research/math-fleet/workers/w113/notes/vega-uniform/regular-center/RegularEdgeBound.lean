import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace VegaRegularPacking

/-- On an edge of the continuous cut box, the only above-166 binary endpoint
has cut 168. Reaching the balanced mass moves a half-unit away at slope at
least four. Ordinary binary endpoints can be interpolated directly. -/
theorem balanced_edge_bound (c₀ c₁ q r slope : ℝ)
    (r0 : 0 ≤ r) (rq : r ≤ q) (chord : c₁ = c₀ + q*slope)
    (lower : c₀ ≤ 166 ∨ (c₀ = 168 ∧ r = 1/2 ∧ slope ≤ -4))
    (upper : c₁ ≤ 166 ∨ (c₁ = 168 ∧ q-r = 1/2 ∧ 4 ≤ slope)) :
    c₀ + r*slope ≤ 166 := by
  rcases lower with low | ⟨ce,re,se⟩
  · rcases upper with high | ⟨ce,re,se⟩
    · rcases le_total slope 0 with nonpos | nonneg
      · have h := mul_nonpos_of_nonneg_of_nonpos r0 nonpos
        linarith only [h,low]
      · have h := mul_le_mul_of_nonneg_right rq nonneg
        linarith only [h, chord, high]
    · have h : (q-r)*slope = slope/2 := by rw [re] <;> ring
      nlinarith only [h, chord, ce, se]
  · rw [ce,re]
    linarith only [se]

/-- Conversion from balanced crossing weight to unordered internal energy
for the 35-unit capacity vector with weighted degree twelve. -/
theorem energy_of_balanced_cut (crossing internal : ℝ)
    (regular : crossing = 210 - 2*internal) (bound : crossing ≤ 166) :
    22 ≤ internal := by
  linarith only [regular,bound]

theorem normalized_regular_lower (internal : ℝ) (bound : 22 ≤ internal) :
    (22:ℝ)/1225 ≤ internal/(35*35) := by
  have same : (35:ℝ)*35=1225 := by norm_num
  rw [same]
  exact div_le_div_of_nonneg_right bound (by norm_num)

end VegaRegularPacking
#print axioms VegaRegularPacking.balanced_edge_bound
#print axioms VegaRegularPacking.energy_of_balanced_cut
#print axioms VegaRegularPacking.normalized_regular_lower
