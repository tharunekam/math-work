import Main
namespace W01MO364725.TwoComponent

private theorem required_row (T : Set (List Int)) (w : Array Int) (r : Space)
    (hn : functional w r ≠ 0)
    (hz : ∀ t ∈ T, relation t ≠ r → relation t ≠ -r → functional w (relation t) = 0)
    (hs : r ∈ Submodule.span ℚ (relation '' T)) : ∃ t ∈ T, relation t = r ∨ relation t = -r := by
  by_contra hn'
  push Not at hn'
  have hle : Submodule.span ℚ (relation '' T) ≤ LinearMap.ker (functional w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    exact hz t ht (hn' t ht).1 (hn' t ht).2
  exact hn (LinearMap.mem_ker.mp (hle hs))

#print axioms required_row

theorem needed₁ (T : Set (List Int)) (hT : T ⊆ actual survivor)
    (hs : r₁ ∈ Submodule.span ℚ (relation '' T)) :
    ∃ t ∈ T, relation t = r₁ ∨ relation t = -r₁ := by
  let w : Array Int := #[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0]
  apply required_row T w _ _ _ hs
  · norm_num [w,functional,r₁,unit]
  · intro t ht hp hn
    have hc := actual_class (hT ht)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h <;>
      first | contradiction | rw [h]; norm_num [w,functional,r₁,r₂,r₃,r₄,unit]

#print axioms needed₁

theorem needed₂ (T : Set (List Int)) (hT : T ⊆ actual survivor)
    (hs : r₂ ∈ Submodule.span ℚ (relation '' T)) :
    ∃ t ∈ T, relation t = r₂ ∨ relation t = -r₂ := by
  let w : Array Int := #[0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0]
  apply required_row T w _ _ _ hs
  · norm_num [w,functional,r₂,unit]
  · intro t ht hp hn
    have hc := actual_class (hT ht)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h <;>
      first | contradiction | rw [h]; norm_num [w,functional,r₁,r₂,r₃,r₄,unit]

#print axioms needed₂

theorem needed₃ (T : Set (List Int)) (hT : T ⊆ actual survivor)
    (hs : r₃ ∈ Submodule.span ℚ (relation '' T)) :
    ∃ t ∈ T, relation t = r₃ ∨ relation t = -r₃ := by
  let w : Array Int := #[0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0]
  apply required_row T w _ _ _ hs
  · norm_num [w,functional,r₃,unit]
  · intro t ht hp hn
    have hc := actual_class (hT ht)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h <;>
      first | contradiction | rw [h]; norm_num [w,functional,r₁,r₂,r₃,r₄,unit]

#print axioms needed₃

theorem needed₄ (T : Set (List Int)) (hT : T ⊆ actual survivor)
    (hs : r₄ ∈ Submodule.span ℚ (relation '' T)) :
    ∃ t ∈ T, relation t = r₄ ∨ relation t = -r₄ := by
  let w : Array Int := #[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0]
  apply required_row T w _ _ _ hs
  · norm_num [w,functional,r₄,unit]
  · intro t ht hp hn
    have hc := actual_class (hT ht)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h <;>
      first | contradiction | rw [h]; norm_num [w,functional,r₁,r₂,r₃,r₄,unit]

#print axioms needed₄

end W01MO364725.TwoComponent
