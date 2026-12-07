import OMAReductions.R_Erdos13_erdos_13_variants_general_R2_H4_R1

/-! A specialization of the verified general cardinality estimate to the lower-half target. -/

namespace Erdos13PriorResult

/-- The registered general theorem directly implies the lower-half child.
The general theorem enters only as an explicit premise. -/
theorem lowerHalf_of_general
    (general : type_of% @Erdos13.erdos_13.variants.general) :
    OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1.H2 := by
  intro r hr hmax W D C
  obtain ⟨E, bound⟩ := general r
  obtain ⟨K, hK⟩ := exists_nat_ge E
  refine ⟨K, ?_⟩
  intro m A hsub hadm _ _ _ _ _ _ _ _ _ _
  have hb := bound ((r+1)*m) A hsub hadm
  have hpos : (r : ℝ) + 1 ≠ 0 := by positivity
  have hquot : (((r+1)*m : ℕ) : ℝ) / ((r:ℝ)+1) = (m:ℝ) := by
    push_cast
    apply (div_eq_iff hpos).2
    ring
  rw [hquot] at hb
  have hh : (A.card : ℝ) ≤ (m : ℝ) + K := hb.trans (add_le_add (le_refl _) hK)
  exact_mod_cast hh

#print axioms lowerHalf_of_general

end Erdos13PriorResult
