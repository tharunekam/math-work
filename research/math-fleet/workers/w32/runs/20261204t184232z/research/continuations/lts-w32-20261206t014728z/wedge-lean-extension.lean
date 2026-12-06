import Mathlib

namespace Fleet661

/-- Local split-coordinate intersection when neither coordinate agrees. -/
theorem split_common_neighbor_two_points {F : Type*} (x y u v s t : F)
    (hx : x ≠ u) (hy : y ≠ v) :
    ((s = x ∨ t = y) ∧ (s = u ∨ t = v)) ↔
      ((s = x ∧ t = v) ∨ (s = u ∧ t = y)) := by
  constructor
  · rintro ⟨hs | ht, hu | hv⟩
    · exact False.elim (hx (hs.symm.trans hu))
    · exact Or.inl ⟨hs, hv⟩
    · exact Or.inr ⟨hu, ht⟩
    · exact False.elim (hy (ht.symm.trans hv))
  · rintro (⟨hs, hv⟩ | ⟨hu, ht⟩)
    · exact ⟨Or.inl hs, Or.inr hv⟩
    · exact ⟨Or.inr ht, Or.inl hu⟩

/-- When exactly one split coordinate agrees, the intersection is its line. -/
theorem split_common_neighbor_shared_line {F : Type*} (x y v s t : F)
    (hy : y ≠ v) :
    ((s = x ∨ t = y) ∧ (s = x ∨ t = v)) ↔ s = x := by
  constructor
  · rintro ⟨hs | ht, hu | hv⟩
    · exact hs
    · exact hs
    · exact hu
    · exact False.elim (hy (ht.symm.trans hv))
  · intro hs
    exact ⟨Or.inl hs, Or.inl hs⟩

/-- Elementary squared packing simplification used in the common-neighbor estimate. -/
theorem wedge_packing_square_bound (R q : ℝ) :
    (1 + 2*R*q)^2 ≤ 2 + 8*R^2*q^2 := by
  nlinarith only [sq_nonneg (1-2*R*q)]

end Fleet661
