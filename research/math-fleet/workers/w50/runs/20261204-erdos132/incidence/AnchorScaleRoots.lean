import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.AnchorScaleSeparation

/-- A positive definite norm of an affine displacement can agree with a
nonzero linear squared length at at most two distinct parameters. -/
theorem norm_roots (h w a b c d : ℝ) (hp : 0<h) (wp : w≠0) (x y : ℝ) (ne : x≠y)
    (hx : h*(a+b*x)^2+(c+d*x)^2=w*x)
    (hy : h*(a+b*y)^2+(c+d*y)^2=w*y) {z : ℝ}
    (hz : h*(a+b*z)^2+(c+d*z)^2=w*z) : z=x ∨ z=y := by
  by_cases zx : z=x
  · exact Or.inl zx
  by_cases zy : z=y
  · exact Or.inr zy
  let lead := h*b^2+d^2
  let lin := 2*h*a*b+2*c*d-w
  have diff (i j : ℝ) (ij : i≠j) (hi : h*(a+b*i)^2+(c+d*i)^2=w*i)
      (hj : h*(a+b*j)^2+(c+d*j)^2=w*j) : lead*(i+j)+lin=0 := by
    exact (mul_eq_zero.mp (show (i-j)*(lead*(i+j)+lin)=0 by
      dsimp only [lead,lin]
      linear_combination hi-hj)).resolve_left (sub_ne_zero.mpr ij)
  have xy := diff x y ne hx hy
  have xz := diff x z (Ne.symm zx) hx hz
  have van : lead=0 := (mul_eq_zero.mp (show (y-z)*lead=0 by
    linear_combination xy-xz)).resolve_left (sub_ne_zero.mpr (Ne.symm zy))
  have b0 : b=0 := by
    by_contra nb
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hp (sq_pos_of_ne_zero nb))
      (sq_nonneg d))) van
  have d0 : d=0 := by
    by_contra nd
    exact (ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hp.le (sq_nonneg b))
      (sq_pos_of_ne_zero nd))) van
  have hl : -w=0 := by simpa [lead,lin,b0,d0] using xy
  exact (wp (neg_eq_zero.mp hl)).elim

end Erdos132.AnchorScaleSeparation
#print axioms Erdos132.AnchorScaleSeparation.norm_roots
