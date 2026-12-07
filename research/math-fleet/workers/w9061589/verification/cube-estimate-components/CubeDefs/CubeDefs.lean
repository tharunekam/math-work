import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace W589
open Set MeasureTheory
noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

def cube : Set Space := {x | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}

private def productCube : Set (Fin 3 → ℝ) := univ.pi (fun _ => Icc (0 : ℝ) 1)

private theorem cube_preimage : cube = WithLp.ofLp ⁻¹' productCube := by
  ext x
  change (∀ i, x i ∈ Icc (0 : ℝ) 1) ↔ ∀ i ∈ (univ : Set (Fin 3)), x i ∈ Icc (0 : ℝ) 1
  exact ⟨fun h i _ => h i, fun h i => h i (mem_univ _)⟩

theorem cube_compact : IsCompact cube := by
  rw [cube_preimage]
  exact (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi (fun _ => isCompact_Icc))

theorem cube_volume : volume cube = 1 := by
  have hm : MeasurableSet productCube := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  rw [cube_preimage, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hm.nullMeasurableSet]
  unfold productCube
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

theorem cube_diff_sq {y z : Space} (hy : y ∈ cube) (hz : z ∈ cube) : ‖z - y‖ ^ 2 ≤ 3 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change (z i - y i) ^ 2 ≤ 1
      have h₁ : 0 ≤ 1 - (z i - y i) := by linarith [(hy i).1, (hz i).2]
      have h₂ : 0 ≤ 1 + (z i - y i) := by linarith [(hy i).2, (hz i).1]
      nlinarith [mul_nonneg h₁ h₂]
    _ = 3 := by simp

theorem cube_diff_norm {y z : Space} (hy : y ∈ cube) (hz : z ∈ cube) :
    ‖z - y‖ ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (cube_diff_sq hy hz)

end
end W589
