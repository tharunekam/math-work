import RectangleSpectrum
import Modulated

namespace Erdos138Rectangle

open Finset E138.Modulated

noncomputable section

variable {P : ℕ} [NeZero P]

def weightedMean (L H : ℕ) (f : ZMod P → ZMod P → ℝ) : ℝ :=
  meanR (fun x r => triangle L x * triangle H r * f x r)

def frequencyMean (ξ η : ZMod P) (f : ZMod P → ZMod P → ℝ) : ℂ :=
  meanC (fun x r => ZMod.stdAddChar (ξ*x + η*r) * (f x r : ℂ))

private theorem swap_four (F : ZMod P → ZMod P → ZMod P → ZMod P → ℂ) :
    (∑ x, ∑ r, ∑ ξ, ∑ η, F x r ξ η) = ∑ ξ, ∑ η, ∑ x, ∑ r, F x r ξ η := by
  classical
  calc
    _ = ∑ u : ZMod P × ZMod P, ∑ v : ZMod P × ZMod P, F u.1 u.2 v.1 v.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ v : ZMod P × ZMod P, ∑ u : ZMod P × ZMod P, F u.1 u.2 v.1 v.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The localized average is an exact finite linear combination of ordinary modulated averages. -/
theorem weightedMean_eq_modes (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P)
    (lpos : 0 < L) (hpos : 0 < H) (f : ZMod P → ZMod P → ℝ) :
    (weightedMean L H f : ℂ) = ∑ ξ : ZMod P, ∑ η : ZMod P,
      rectangleCoefficient L H hL hH ξ η * frequencyMean ξ η f := by
  classical
  let t : ℝ := ((P : ℝ) ^ 2)⁻¹
  let K (x r ξ η : ZMod P) : ℂ := rectangleCoefficient L H hL hH ξ η *
      (ZMod.stdAddChar (ξ * x + η * r) * (f x r : ℂ))
  have expansion (x r : ZMod P) : ((triangle L x * triangle H r * f x r : ℝ) : ℂ) =
      ∑ ξ : ZMod P, ∑ η : ZMod P, K x r ξ η := by
    simp only [Complex.ofReal_mul]
    rw [rectangle_synthesis L H hL hH lpos hpos]
    simp only [Finset.sum_mul, K, mul_assoc]
  calc
    _ = (t : ℂ) * ∑ x : ZMod P, ∑ r : ZMod P, ((triangle L x * triangle H r * f x r : ℝ) : ℂ) := by
      simp [weightedMean, meanR, t]
    _ = (t : ℂ) * ∑ x : ZMod P, ∑ r : ZMod P, ∑ ξ : ZMod P, ∑ η : ZMod P, K x r ξ η := by
      simp_rw [expansion]
    _ = (t : ℂ) * ∑ ξ : ZMod P, ∑ η : ZMod P, ∑ x : ZMod P, ∑ r : ZMod P, K x r ξ η := by
      rw [swap_four K]
    _ = _ := by
      simp only [frequencyMean, meanC, K, t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      apply Finset.sum_congr rfl
      intro η _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- Uniform control of all Fourier modulations implies the same bound for the localized real mean. -/
theorem weightedMean_bound (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P)
    (lpos : 0 < L) (hpos : 0 < H) (f : ZMod P → ZMod P → ℝ) {B : ℝ}
    (modes : ∀ ξ η : ZMod P, ‖frequencyMean ξ η f‖ ≤ B) : |weightedMean L H f| ≤ B := by
  classical
  calc
    _ = ‖(weightedMean L H f : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ ξ : ZMod P, ∑ η : ZMod P, rectangleCoefficient L H hL hH ξ η * frequencyMean ξ η f‖ := by
      rw [weightedMean_eq_modes L H hL hH lpos hpos]
    _ ≤ ∑ ξ : ZMod P, ‖∑ η : ZMod P, rectangleCoefficient L H hL hH ξ η * frequencyMean ξ η f‖ :=
      norm_sum_le _ _
    _ ≤ ∑ ξ : ZMod P, ∑ η : ZMod P, ‖rectangleCoefficient L H hL hH ξ η‖ * B := by
      apply Finset.sum_le_sum
      intro ξ _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro η _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (modes ξ η) (norm_nonneg _)
    _ = B := by simp only [← Finset.sum_mul, rectangleCoefficient_mass L H hL hH lpos hpos, one_mul]

#print axioms weightedMean_bound
end
end Erdos138Rectangle
