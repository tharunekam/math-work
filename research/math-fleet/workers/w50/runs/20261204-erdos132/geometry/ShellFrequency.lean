import ShellFrequencyTable
import Mathlib.Data.Rat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.ShellFrequency

open Erdos132.ShellFrequencyTable

/-- The kernel table uses exactly Mathlib's square-root function. -/
theorem same_root (q : ℚ) : squareRoot q = Rat.sqrt q := rfl

/-- A shared normalized squared radius forces the slope used in the table. -/
theorem actual_overlap {h j s t x f : ℚ} (hx : 0<x) (hd : s≠t)
    (p : x+h/x=f+s) (q : x+j/x=f+t) :
    x=(h-j)/(s-t) ∧ f=x+h/x-s := by
  constructor
  · apply (eq_div_iff (sub_ne_zero.mpr hd)).2
    field_simp [ne_of_gt hx] at p q
    nlinarith only [p,q]
  · linarith only [p]

/-- Every positive rational pair satisfying a row contributes its actual
larger-to-smaller squared radius ratio to the kernel-checked list. -/
theorem actual_ratio {h s f x y : ℚ} (hy : 0<y) (hxy : y≤x)
    (prod : x*y=h) (sum : x+y=f+s) :
    x/y ∈ ratioFor (h,s) f := by
  have hx : 0<x := lt_of_lt_of_le hy hxy
  have ss : 0<f+s := by rw [← sum]; exact add_pos hx hy
  have diff : (f+s)*(f+s)-4*h=(x-y)*(x-y) := by rw [← sum,← prod]; ring
  have root : squareRoot ((f+s)*(f+s)-4*h)=x-y := by
    rw [same_root,diff,Rat.sqrt_eq,abs_of_nonneg (sub_nonneg.mpr hxy)]
  have ok : 0<f+s ∧ squareRoot ((f+s)*(f+s)-4*h) * squareRoot ((f+s)*(f+s)-4*h)
                    = (f+s)*(f+s)-4*h := ⟨ss,by rw [root]; exact diff.symm⟩
  unfold ratioFor
  dsimp only [Prod.fst,Prod.snd]
  rw [if_pos ok, List.mem_singleton, root]
  have half : (f+s+(x-y))/2=x := by linarith
  rw [half,← prod]
  field_simp [ne_of_gt hx,ne_of_gt hy] <;> ring

#print axioms same_root
#print axioms actual_overlap
#print axioms actual_ratio
end Erdos132.ShellFrequency
