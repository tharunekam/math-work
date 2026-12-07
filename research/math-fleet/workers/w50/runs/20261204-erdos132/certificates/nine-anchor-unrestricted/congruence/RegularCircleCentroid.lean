import RegularPathRigidity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.RegularPathRigidity

open Finset

private theorem row_formula {n : ℕ} (p : Fin n → ℂ) (x : ℂ) :
    ∑ j,‖x-p j‖^2 =
      (n:ℝ)*(x.re^2+x.im^2)+(∑ j,(p j).re^2+(p j).im^2)-
      (2*x.re)*(∑ j,(p j).re)-(2*x.im)*(∑ j,(p j).im) := by
  have each (j : Fin n) : ‖x-p j‖^2 =
      (x.re^2+x.im^2)+((p j).re^2+(p j).im^2)-(2*x.re)*(p j).re-(2*x.im)*(p j).im := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    ring
  simp only [each,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- If all rows of the squared distance matrix have the same sum, every
site lies on a circle centered at the arithmetic mean of the sites. -/
theorem common_circle {n : ℕ} (p : Fin n → ℂ) (nonempty : 0<n)
    (rows : ∀ i j : Fin n,∑ a,‖p i-p a‖^2=∑ a,‖p j-p a‖^2) :
    ∃ c : ℂ,∀ i j : Fin n,‖p i-c‖=‖p j-c‖ := by
  let X : ℝ := ∑ a,(p a).re
  let Y : ℝ := ∑ a,(p a).im
  let c : ℂ := ⟨X/(n:ℝ),Y/(n:ℝ)⟩
  have hn : (n:ℝ)≠0 := by exact_mod_cast nonempty.ne'
  have sx : (n:ℝ)*c.re=X := by
    change (n:ℝ)*(X/(n:ℝ))=X
    field_simp [hn]
  have sy : (n:ℝ)*c.im=Y := by
    change (n:ℝ)*(Y/(n:ℝ))=Y
    field_simp [hn]
  refine ⟨c,?_⟩
  intro i j
  have h := rows i j
  rw [row_formula,row_formula] at h
  change (n:ℝ)*((p i).re^2+(p i).im^2)+(∑ a,(p a).re^2+(p a).im^2)-
      2*(p i).re*X-2*(p i).im*Y =
    (n:ℝ)*((p j).re^2+(p j).im^2)+(∑ a,(p a).re^2+(p a).im^2)-
      2*(p j).re*X-2*(p j).im*Y at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply mul_left_cancel₀ hn
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  linear_combination h - 2*((p i).re-(p j).re)*sx - 2*((p i).im-(p j).im)*sy

end Erdos132.RegularPathRigidity
#print axioms Erdos132.RegularPathRigidity.common_circle
