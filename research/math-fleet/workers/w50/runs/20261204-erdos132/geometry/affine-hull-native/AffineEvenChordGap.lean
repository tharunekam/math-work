import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

namespace Erdos132.AffineHull
open Real

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine images of two generating directions need not be orthogonal. -/
noncomputable def direction (u v : E) (x : ℝ) : E := cos x • u + sin x • v

theorem neighboring_direction_sum (u v : E) (x θ : ℝ) :
    direction u v (x+θ) + direction u v (x-θ) = (2*cos θ) • direction u v x := by
  have hc : cos (x+θ)+cos (x-θ)=2*cos θ*cos x := by rw [cos_add,cos_sub]; ring
  have hs : sin (x+θ)+sin (x-θ)=2*cos θ*sin x := by rw [sin_add,sin_sub]; ring
  unfold direction
  calc
    _ = (cos (x+θ)+cos (x-θ)) • u + (sin (x+θ)+sin (x-θ)) • v := by
      rw [add_smul,add_smul]
      abel
    _ = _ := by rw [hc,hs,smul_add,smul_smul,smul_smul]

theorem neighboring_grid_bound (u v : E) (x θ : ℝ) (hc : 0 ≤ cos θ) :
    cos θ * ‖direction u v x‖ ≤ max ‖direction u v (x+θ)‖ ‖direction u v (x-θ)‖ := by
  have tri := norm_add_le (direction u v (x+θ)) (direction u v (x-θ))
  rw [neighboring_direction_sum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) hc)] at tri
  have plus := le_max_left ‖direction u v (x+θ)‖ ‖direction u v (x-θ)‖
  have minus := le_max_right ‖direction u v (x+θ)‖ ‖direction u v (x-θ)‖
  linarith

/-- Every positive maximal stretch on the antipodal grid has strictly less
step-(m-2) length than the maximal step-(m-1) length on the interlaced grid. -/
theorem even_interlaced_gap {θ M M' : ℝ} (hθ : 0 < θ) (hcap : θ ≤ π/2) (hM : 0 < M)
    (neighbor : cos θ * M ≤ M') : 2*cos (2*θ)*M < 2*cos θ*M' := by
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hcap⟩
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  have strict : 2*cos (2*θ)*M < 2*cos θ*(cos θ*M) := by
    rw [show 2*θ=θ+θ by ring,cos_add]
    nlinarith [mul_pos (sq_pos_of_pos hs) hM]
  exact strict.trans_le (mul_le_mul_of_nonneg_left neighbor (mul_nonneg (by norm_num) hc))

theorem even_neighboring_chords (u v : E) (x θ : ℝ) (hθ : 0 < θ) (hcap : θ ≤ π/2)
    (hM : 0 < ‖direction u v x‖) :
    2*cos (2*θ)*‖direction u v x‖ <
      2*cos θ*max ‖direction u v (x+θ)‖ ‖direction u v (x-θ)‖ := by
  apply even_interlaced_gap hθ hcap hM
  exact neighboring_grid_bound u v x θ (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hcap⟩)

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.neighboring_direction_sum
#print axioms Erdos132.AffineHull.neighboring_grid_bound
#print axioms Erdos132.AffineHull.even_interlaced_gap
#print axioms Erdos132.AffineHull.even_neighboring_chords
