import Mathlib

namespace FleetHelpers.HeavyPairCover

theorem threshold_covers {x y t g : ℝ} (hy : 0 ≤ y) (edge : g < x*y) :
    t < x ∨ g < t*y := by
  by_cases h : t < x
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le edge (mul_le_mul_of_nonneg_right (le_of_not_gt h) hy))

theorem threshold_inside_cover {I J : Type*} [DecidableEq I] [DecidableEq J]
    (left selectedL : Finset I) (right selectedR : Finset J)
    (w : I → ℝ) (v : J → ℝ) (g : ℝ) (hg : 0 ≤ g)
    (covers : ∀ i ∈ left, ∀ j ∈ right, g < w i*v j → i ∈ selectedL ∨ j ∈ selectedR) :
    ∃ t : ℝ, (t = 0 ∨ ∃ i ∈ left, t = w i) ∧
      left.filter (fun i => t < w i) ⊆ selectedL ∧
      right.filter (fun j => g < t*v j) ⊆ selectedR := by
  classical
  let omitted := left.filter (fun i => i ∉ selectedL)
  by_cases hn : omitted.Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image omitted w hn
    have hpair : i ∈ left ∧ i ∉ selectedL := Finset.mem_filter.mp hi
    refine ⟨w i, Or.inr ⟨i,hpair.1,rfl⟩, ?_, ?_⟩
    · intro k hk
      obtain ⟨hkl,hgt⟩ := Finset.mem_filter.mp hk
      by_contra hkn
      have hko : k ∈ omitted := Finset.mem_filter.mpr ⟨hkl,hkn⟩
      exact (not_lt_of_ge (hm k hko)) hgt
    · intro j hj
      obtain ⟨hjr,hgt⟩ := Finset.mem_filter.mp hj
      exact (covers i hpair.1 j hjr hgt).resolve_left hpair.2
  · refine ⟨0, Or.inl rfl, ?_, ?_⟩
    · intro k hk
      by_contra hkn
      exact hn ⟨k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,hkn⟩⟩
    · intro j hj
      have hgt := (Finset.mem_filter.mp hj).2
      simp only [zero_mul] at hgt
      exact False.elim ((not_lt_of_ge hg) hgt)

theorem threshold_price_le {I J : Type*} [DecidableEq I] [DecidableEq J]
    (left selectedL : Finset I) (right selectedR : Finset J)
    (w : I → ℝ) (v : J → ℝ) (g : ℝ) (hg : 0 ≤ g)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ j, 0 ≤ v j)
    (covers : ∀ i ∈ left, ∀ j ∈ right, g < w i*v j → i ∈ selectedL ∨ j ∈ selectedR) :
    ∃ t : ℝ, (t = 0 ∨ ∃ i ∈ left, t = w i) ∧
      (left.filter (fun i => t < w i)).sum w +
        (right.filter (fun j => g < t*v j)).sum v ≤ selectedL.sum w + selectedR.sum v := by
  classical
  obtain ⟨t,ht,hl,hr⟩ := threshold_inside_cover left selectedL right selectedR w v g hg covers
  exact ⟨t,ht,add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg hl (fun i _ _ => hw i))
    (Finset.sum_le_sum_of_subset_of_nonneg hr (fun j _ _ => hv j))⟩

theorem rectangle_cover {I J : Type*} (left selectedL : I → Prop)
    (right selectedR : J → Prop)
    (covers : ∀ i, left i → ∀ j, right j → selectedL i ∨ selectedR j) :
    (∀ i, left i → selectedL i) ∨ (∀ j, right j → selectedR j) := by
  classical
  by_cases h : ∀ i, left i → selectedL i
  · exact Or.inl h
  · push Not at h
    obtain ⟨i,hi,hu⟩ := h
    exact Or.inr (fun j hj => (covers i hi j hj).resolve_left hu)

end FleetHelpers.HeavyPairCover
