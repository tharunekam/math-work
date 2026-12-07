import Mathlib

open scoped BigOperators

namespace FleetHelpers.DistanceInteractionArithmetic

theorem binary_distance (a b : Bool) :
    (if a = b then (0 : ℝ) else 1) =
      (if a then (1 : ℝ) else 0) + (if b then (1 : ℝ) else 0) -
        2 * (if a then (1 : ℝ) else 0) * (if b then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> norm_num

theorem finite_square {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := by
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem weighted_cross_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (f : ι → ℝ) (h : ι → κ → ℝ) :
    (∑ b, q b * (∑ i, p i * f i * h i b) ^ 2) =
      ∑ b, ∑ i, ∑ j, p i * p j * f i * f j * q b * h i b * h j b := by
  apply Finset.sum_congr rfl
  intro b _
  rw [finite_square]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cross_trace_nonnegative {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (f : ι → ℝ) (h : ι → κ → ℝ)
    (hq : ∀ b, 0 ≤ q b) :
    0 ≤ ∑ b, ∑ i, ∑ j, p i * p j * f i * f j * q b * h i b * h j b := by
  rw [← weighted_cross_trace p q f h]
  exact Finset.sum_nonneg (fun b _ => mul_nonneg (hq b) (sq_nonneg _))

theorem variance_tangent (v : ℝ) : (8 / 3) * v - 4 / 9 ≤ 4 * v ^ 2 := by
  nlinarith [sq_nonneg (v - 1 / 3)]

theorem shifted_rank_identity (w a b t : ℝ) :
    w * a ^ 2 + (1 - w) * b ^ 2 =
      2 * t * (w * a + (1 - w) * b) - t ^ 2 +
      w * (a - t) ^ 2 + (1 - w) * (b - t) ^ 2 := by ring

end FleetHelpers.DistanceInteractionArithmetic
