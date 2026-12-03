import PositiveIndex

/-! Positive records can also be defined by comparison only with smaller
positive eligible integers, as in the OEIS sequence. -/
namespace A379773
open OMA.S_oeis_a379773

private theorem eligible_at_least_twentyfour {k : ℕ} (hk : 0 < k) (he : InA378767 k) :
    24 ≤ k := by
  by_contra! hlt
  obtain ⟨hn,m,hm,hd⟩ := he
  have hb := Nat.le_of_dvd hk hd
  have hm2 : m = 2 := by
    by_contra! h
    have h3 : 3 ≤ m := by omega
    have ht := Nat.pow_le_pow_left h3 3
    norm_num at ht
    omega
  subst m
  change 8 ∣ k at hd
  obtain ⟨j,rfl⟩ := hd
  have hj : j=1 ∨ j=2 := by omega
  rcases hj with rfl|rfl
  · exact hn ⟨2,3,Nat.prime_iff.mp Nat.prime_two,by decide,by decide⟩
  · exact hn ⟨2,4,Nat.prime_iff.mp Nat.prime_two,by decide,by decide⟩

private theorem first_eligible_positive_count : InA378767 24 ∧ 0 < count 24 := by
  have ha : Admissible [3,1] := by
    refine ⟨by decide,?_,3,by decide,by decide⟩
    intro e he
    simp at he
    omega
  obtain ⟨hel,hscore⟩ := value_admissible ha
  have hv : value [3,1]=24 := by decide +kernel
  have hs : score [3,1]=1 := by decide
  rw [hv] at hel hscore
  exact ⟨hel,by omega⟩

theorem positiveRecord_iff_positive_comparison (k : ℕ) :
    positiveRecord k ↔ 0 < k ∧ InA378767 k ∧
      ∀ j : ℕ, 0 < j → j < k → InA378767 j → count j < count k := by
  constructor
  · rintro ⟨hpos,hel,hrec⟩
    exact ⟨hpos,hel,fun j _ hj he => hrec j hj he⟩
  · rintro ⟨hpos,hel,hrec⟩
    refine ⟨hpos,hel,fun j hj he => ?_⟩
    by_cases hz : j=0
    · subst j
      have zero_count : count 0 = 0 := by simp [count]
      rw [zero_count]
      obtain ⟨h24,hpos24⟩ := first_eligible_positive_count
      rcases (eligible_at_least_twentyfour hpos hel).eq_or_lt with h|h
      · simpa only [← h] using hpos24
      · exact hpos24.trans (hrec 24 (by decide) h h24)
    · exact hrec j (Nat.pos_of_ne_zero hz) hj he

#print axioms positiveRecord_iff_positive_comparison
end A379773
