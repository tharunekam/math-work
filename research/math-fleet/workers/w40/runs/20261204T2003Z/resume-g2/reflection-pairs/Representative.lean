import W40Pairs911

namespace W40PairExample
open W40PairData W40Reflection W40Coloring

theorem every_pair {e : Nat} (he : e ∈ records) {h : Coloring}
    (hl : Holds h (cube (left e))) (hr : Holds (mirror h) (cube (right e))) : Target h := by
  apply target (n:=left e) (m:=right e) _ hl hr
  apply Bool.or_eq_true_iff.mpr
  exact Or.inl (List.any_eq_true.mpr ⟨e,he,by simp⟩)

theorem every_reversed_pair {e : Nat} (he : e ∈ records) {h : Coloring}
    (hr : Holds h (cube (right e))) (hl : Holds (mirror h) (cube (left e))) : Target h := by
  apply target (n:=right e) (m:=left e) _ hr hl
  apply Bool.or_eq_true_iff.mpr
  exact Or.inr (List.any_eq_true.mpr ⟨e,he,by simp⟩)

set_option maxRecDepth 8192 in
theorem pair15_26_present : closed 15 26 = true := by decide +kernel

theorem pair15_26 {h : Coloring} (hl : Holds h (cube 15))
    (hr : Holds (mirror h) (cube 26)) : Target h := target pair15_26_present hl hr

theorem pair26_15 {h : Coloring} (hl : Holds h (cube 26))
    (hr : Holds (mirror h) (cube 15)) : Target h := by
  apply target_mirror h
  exact pair15_26 hr (by simpa only [mirror_twice] using hl)

end W40PairExample
#print axioms W40PairExample.every_pair
#print axioms W40PairExample.every_reversed_pair
#print axioms W40PairExample.pair15_26
#print axioms W40PairExample.pair26_15
