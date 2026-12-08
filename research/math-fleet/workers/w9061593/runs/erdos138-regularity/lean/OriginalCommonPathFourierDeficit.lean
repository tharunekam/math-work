import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

open Finset
open scoped BigOperators ComplexConjugate

namespace E138Regularity.OriginalFourierDeficit

/-- Exact weighted squared phase distance, before estimating the Fourier coefficient loss. -/
theorem weighted_phase_distance {X : Type*} [Fintype X] (w : X → ℝ) (u v : X → ℂ)
    (hu : ∀ x, Complex.normSq (u x) = 1) (hv : ∀ x, Complex.normSq (v x) = 1) :
    ∑ x, w x * Complex.normSq (u x-v x) =
      2 * ((∑ x, w x) - ∑ x, w x * (u x * conj (v x)).re) := by
  calc
    _ = ∑ x, (2*w x - 2*(w x * (u x * conj (v x)).re)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Complex.normSq_sub,hu,hv]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- A shared physical weight may be smaller than each edge-observation weight. Replacing a whole
path costs only the number of its edges times the sum of their weighted squared inaccuracies. -/
theorem common_path_squared_error {I X : Type*} [Fintype I] [Fintype X]
    (W d : X → ℝ) (edge err : I → X → ℝ) (nonneg : ∀ x, 0 ≤ W x)
    (common : ∀ i x, W x ≤ edge i x) (distance : ∀ x, 0 ≤ d x)
    (telescope : ∀ x, d x ≤ ∑ i, err i x) :
    (∑ x, W x*(d x)^2) ≤ (Fintype.card I : ℝ) * ∑ i, ∑ x, edge i x*(err i x)^2 := by
  have point (x : X) : W x * (d x)^2 ≤
      (Fintype.card I : ℝ) * ∑ i, edge i x*(err i x)^2 := by
    have cauchy : (∑ i, err i x)^2 ≤ (Fintype.card I : ℝ) * ∑ i, (err i x)^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) (fun i => err i x)
    have squared := pow_le_pow_left₀ (distance x) (telescope x) 2
    calc
      _ ≤ W x * ((Fintype.card I : ℝ) * ∑ i, (err i x)^2) :=
        mul_le_mul_of_nonneg_left (squared.trans cauchy) (nonneg x)
      _ = (Fintype.card I : ℝ) * ∑ i, W x * (err i x)^2 := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (common i x) (sq_nonneg _)) (by positivity)
  calc
    _ ≤ ∑ x, (Fintype.card I : ℝ) * ∑ i, edge i x*(err i x)^2 := Finset.sum_le_sum fun x _ => point x
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]

/-- On a prime field TWO original origins suffice to identify a true frequency, despite an
arbitrary nonzero constant phase factor. This is the exact zero-deficit branch. -/
theorem same_mode_from_two_origins {p : ℕ} [Fact p.Prime] (χ ψ : AddChar (ZMod p) ℂ)
    {u v : ZMod p} (different : v ≠ u) {c d : ℂ} (live : c ≠ 0)
    (atFirst : c*χ u = d*ψ u) (atSecond : c*χ v = d*ψ v) : χ = ψ := by
  have hu : χ u ≠ 0 := by
    intro zero
    have one := χ.map_add_eq_mul u (-u)
    simp [zero] at one
  have split (f : AddChar (ZMod p) ℂ) : f u * f (v-u) = f v := by
    rw [← f.map_add_eq_mul]
    congr 1
    abel
  have both : (c*χ u)*χ (v-u) = (c*χ u)*ψ (v-u) := calc
    _ = c*χ v := by rw [mul_assoc,split]
    _ = d*ψ v := atSecond
    _ = (d*ψ u)*ψ (v-u) := by rw [mul_assoc,split]
    _ = _ := by rw [atFirst]
  have same := mul_left_cancel₀ (mul_ne_zero live hu) both
  ext x
  let n := (x/(v-u)).val
  have represent : n • (v-u) = x := by
    rw [nsmul_eq_mul]
    change (((x/(v-u)).val : ℕ) : ZMod p) * (v-u) = x
    rw [ZMod.natCast_zmod_val,div_mul_cancel₀ _ (sub_ne_zero.mpr different)]
  rw [← represent,χ.map_nsmul_eq_pow,ψ.map_nsmul_eq_pow,same]

end E138Regularity.OriginalFourierDeficit
