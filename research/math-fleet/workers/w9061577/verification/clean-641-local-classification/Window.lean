import AllModuli

namespace W9061577.LocalWindow

open W9061577.LocalCriterion W9061577.LocalAllModuli

theorem flag_iff_root (j : ℕ) (hj : j≠0) :
    residueTest j=true ↔ ∃ z : ℤ, (j:ℤ) ∣ z^3-z-210768 := by
  let _ : NeZero j := ⟨hj⟩
  simp only [residueTest,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨z,_,hz⟩
    have hr := (ZMod.natCast_eq_natCast_iff' (z^3) (z+210768) j).mpr hz
    refine ⟨(z:ℤ),(ZMod.intCast_zmod_eq_zero_iff_dvd _ j).mp ?_⟩
    push_cast at hr ⊢
    linear_combination hr
  · rintro ⟨z,hz⟩
    let x:ZMod j := z
    refine ⟨x.val,x.val_lt,(ZMod.natCast_eq_natCast_iff' _ _ j).mp ?_⟩
    have hr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ j).mpr hz
    push_cast at hr ⊢
    simp only [ZMod.natCast_zmod_val]
    change (z:ZMod j)^3=(z:ZMod j)+210768
    linear_combination hr

/-- The explicit 94-entry table is the exact list of positive feasible signed midpoint magnitudes. -/
theorem signed_320 (j : ℕ) (hj : 0<j) (hbound : j≤320) :
    (allCongruences 8782 (j:ℤ) ↔ j∈admissibleThrough320) ∧
    (allCongruences 8782 (-(j:ℤ)) ↔ j∈admissibleThrough320) := by
  have hcast : (j:ℤ)≠0 := by omega
  have ht : residueTest j=true ↔ j∈admissibleThrough320 := by
    rw [←checked_residues]
    simp [List.mem_filter,show j<321 by omega]
  have base := (flag_iff_root j (by omega)).symm.trans ht
  have hnum : (24:ℤ)*8782=210768 := by decide
  constructor
  · rw [single_modulus_iff 8782 _ hcast,hnum]
    exact base
  · rw [single_modulus_iff 8782 _ (neg_ne_zero.mpr hcast),hnum]
    simpa only [neg_dvd] using base

theorem zero_excluded : ¬allCongruences 8782 0 := by
  intro h
  obtain ⟨a,c,q,hq⟩ := h 5 (by decide)
  have hdiv : (5:ℤ) ∣ expression 8782 0 a c := by
    rw [expression_eq,hq]
    exact ⟨24*q,by ring⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hdiv
  have bad : ∀ x : ZMod 5, x^3-x≠210768 := by decide
  apply bad (2*(c:ZMod 5)+1)
  simp [expression, W9061577.LocalEquivalence.target] at hz
  linear_combination hz

end W9061577.LocalWindow
