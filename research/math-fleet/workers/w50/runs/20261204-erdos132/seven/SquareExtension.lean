module
public import AnchorGram
public section

namespace Erdos132.Seven

/-- Exact squared-distance constraints for a fifth site relative to the
four vertices (0,0), (1,0), (0,1), (1,1) of a square. -/
theorem square_code_equations (u v : ℝ) :
    let d := u^2+v^2
    let e := (u-1)^2+v^2
    let f := u^2+(v-1)^2
    let g := (u-1)^2+(v-1)^2
    d+g=e+f ∧ (d+1-e)^2+(d+1-f)^2=4*d := by
  dsimp
  constructor <;> ring

/-- If the two frequent squared lengths are 1 and 2, and the third is
the diameter y>2, an extension of a unit square lies on a side bisector.
All 81 ordered four-distance codes are covered. -/
theorem square_code_bisector (y d e f g : ℝ) (hy : 2 < y)
    (hd : d=1 ∨ d=2 ∨ d=y) (he : e=1 ∨ e=2 ∨ e=y)
    (hf : f=1 ∨ f=2 ∨ f=y) (hg : g=1 ∨ g=2 ∨ g=y)
    (par : d+g=e+f) (norm : (d+1-e)^2+(d+1-f)^2=4*d) :
    (d=e ∧ f=g) ∨ (d=f ∧ e=g) := by
  rcases hd with hd | hd | hd <;> rcases he with he | he | he <;>
    rcases hf with hf | hf | hf <;> rcases hg with hg | hg | hg <;>
    subst d <;> subst e <;> subst f <;> subst g <;> first
      | exact Or.inl ⟨rfl,rfl⟩
      | exact Or.inr ⟨rfl,rfl⟩
      | exfalso; linarith only [par,hy]
      | (exfalso
         have h3 : y=3 := by linarith only [par]
         norm_num [h3] at norm)

/-- On opposite arms of the square bisectors, both beyond distance one
from the center, the mutual squared distance exceeds the squared distance
from the first site to its farthest square vertex. -/
theorem square_opposite_arms (r s : ℝ) (hr : 1 < r) (hs : 1 < s) :
    r^2+r+1/2 < (r+s)^2 := by
  nlinarith [mul_pos (show 0 < r by linarith) (show 0 < s-1 by linarith),
    mul_pos (show 0 < s-1 by linarith) (show 0 < s+1 by linarith)]

end Erdos132.Seven
#print axioms Erdos132.Seven.square_opposite_arms
#print axioms Erdos132.Seven.square_code_equations
#print axioms Erdos132.Seven.square_code_bisector
