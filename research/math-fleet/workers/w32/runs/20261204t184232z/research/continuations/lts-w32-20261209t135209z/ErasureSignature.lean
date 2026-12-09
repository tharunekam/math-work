import Mathlib

namespace Fleet661

/-- Actual label separation when one residue is erased and the other is not. -/
theorem erased_signature_label_disjoint {F : Type*} [Field F]
    (a x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    a ≠ a-x*y := by
  intro h
  have hz : x*y=0 := by linear_combination h
  exact (mul_ne_zero hx hy) hz

end Fleet661
