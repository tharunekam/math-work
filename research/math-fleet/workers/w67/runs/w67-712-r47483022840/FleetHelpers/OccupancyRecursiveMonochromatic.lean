import Mathlib

open scoped BigOperators

namespace FleetHelpers.OccupancyRecursiveMonochromatic

theorem geometric_completion (a F : ℝ) (n : ℕ) :
    (1-a) * (∑ i ∈ Finset.range n, F*a^i) = F*(1-a^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem numerator_shift (r q x y : ℝ) :
    r*q*(x-1) - (r*(q-r+1)+1)*(y-1) =
      (r*q*x - (r*(q-r+1)+1)*y) - (r*(r-1)-1) := by
  ring

theorem rank_three_sign (q : ℝ) :
    3*q*(q^2-1) - (3*(q-3+1)+1)*((q+1)^2-1) = q*(7-q) := by
  ring

theorem bracket_chord (N A l x u : ℝ) :
    (u-l)*((N-x)*x-N*A) =
      (u-x)*((N-l)*l-N*A) + (x-l)*((N-u)*u-N*A) +
        (u-l)*(x-l)*(u-x) := by
  ring

theorem bracket_min (N A l x u c : ℝ) (hlu : l < u)
    (hl : l ≤ x) (hu : x ≤ u)
    (h₁ : c ≤ (N-l)*l-N*A) (h₂ : c ≤ (N-u)*u-N*A) :
    c ≤ (N-x)*x-N*A := by
  have hp : 0 < u-l := sub_pos.mpr hlu
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hl)
  have h₅ : 0 ≤ (u-l)*(x-l)*(u-x) :=
    mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu)
  have hb : (u-l)*c ≤ (u-l)*((N-x)*x-N*A) := by
    rw [bracket_chord]
    calc
      (u-l)*c = (u-x)*c+(x-l)*c := by ring
      _ ≤ (u-x)*((N-l)*l-N*A)+(x-l)*((N-u)*u-N*A) := add_le_add h₃ h₄
      _ ≤ _ := le_add_of_nonneg_right h₅
  by_contra! hn
  exact (not_lt_of_ge hb) (mul_lt_mul_of_pos_left hn hp)

theorem rank_three_completion :
    ((2187:ℚ)/6656)/(1-1/8^2) = 243/728 ∧
    ((1458:ℚ)/4459)/(1-1/7^2) = 243/728 ∧
    (2187:ℚ)/6656 < 243/728 := by
  norm_num

end FleetHelpers.OccupancyRecursiveMonochromatic
