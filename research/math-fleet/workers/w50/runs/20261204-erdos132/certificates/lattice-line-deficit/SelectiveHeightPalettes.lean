import VerticalSpectrumLayers

namespace Erdos132.SelectiveHeightPalettes

open scoped BigOperators

/-- Take only as many distinct capacities as there are source rows. The
threshold dominance proved by the geometric layer count still holds. -/
theorem select {α β : Type*} (Y : Finset α) (G : Finset β) (w : α → ℕ) (cap : β → ℕ)
    (available : Y.card≤G.card)
    (dominance : ∀ k, (Y.filter fun y => k<w y).card ≤ (G.filter fun g => k<cap g).card) :
    ∃ U ⊆ G, U.card=Y.card ∧ (∑ y ∈ Y, w y) ≤ ∑ g ∈ U, cap g := by
  classical
  have candidates : (G.powersetCard Y.card).Nonempty :=
    Finset.powersetCard_nonempty.mpr available
  obtain ⟨U,hU,opt⟩ := Finset.exists_max_image (G.powersetCard Y.card)
    (fun V : Finset β => ∑ v ∈ V, cap v) candidates
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hU
  have priority (u : β) (hu : u∈U) (g : β) (hg : g∈G) (notin : g∉U) : cap g≤cap u := by
    let V := insert g (U.erase u)
    have gnew : g∉U.erase u := fun h => notin (Finset.mem_of_mem_erase h)
    have inSet : V∈G.powersetCard Y.card := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with eq | old
        · simpa only [eq] using hg
        · exact sub (Finset.mem_of_mem_erase old)
      · have removed := Finset.card_erase_add_one hu
        simp only [V,Finset.card_insert_of_notMem gnew]
        omega
    have better := opt V inSet
    have val := Finset.sum_erase_add U cap hu
    simp only [V,Finset.sum_insert gnew] at better
    omega
  have cuts (k : ℕ) : (Y.filter fun y => k<w y).card ≤ (U.filter fun u => k<cap u).card := by
    by_cases allChosen : G.filter (fun g => k<cap g) ⊆ U
    · apply (dominance k).trans
      apply Finset.card_le_card
      intro g h
      exact Finset.mem_filter.mpr ⟨allChosen h,(Finset.mem_filter.mp h).2⟩
    · obtain ⟨g,hg,missing⟩ := Finset.not_subset.mp allChosen
      have high := Finset.mem_filter.mp hg
      have full : U.filter (fun u => k<cap u)=U := by
        ext u
        constructor
        · exact fun h => (Finset.mem_filter.mp h).1
        · intro hu
          exact Finset.mem_filter.mpr ⟨hu,high.2.trans_le (priority u hu g high.1 missing)⟩
      rw [full,card]
      exact Finset.card_filter_le _ _
  refine ⟨U,sub,card,?_⟩
  let T := ∑ y ∈ Y, w y
  calc
    _ = ∑ y ∈ Y, min T (w y) := by
      apply Finset.sum_congr rfl
      intro y hy
      have bounded : w y≤T := Finset.single_le_sum (fun x _ => Nat.zero_le (w x)) hy
      exact (min_eq_right bounded).symm
    _ = ∑ k ∈ Finset.range T, (Y.filter fun y => k<w y).card :=
      (Erdos132.VerticalSpectrumLayers.truncated_sum Y w T).symm
    _ ≤ ∑ k ∈ Finset.range T, (U.filter fun g => k<cap g).card :=
      Finset.sum_le_sum fun k _ => cuts k
    _ = ∑ g ∈ U, min T (cap g) :=
      Erdos132.VerticalSpectrumLayers.truncated_sum U cap T
    _ ≤ _ := Finset.sum_le_sum fun g _ => min_le_right _ _

theorem different_gaps (Y G : Finset ℝ) (w cap : ℝ → ℕ)
    (available : Y.card≤G.card)
    (between : ∀ a ∈ Y, ∀ b ∈ Y, a ≤ b →
      b-a∈G ∧ min (w a) (w b)≤cap (b-a)) :
    ∃ U ⊆ G, U.card=Y.card ∧ (∑ y ∈ Y, w y) ≤ ∑ v ∈ U, cap v :=
  select Y G w cap available (fun k => Erdos132.VerticalSpectrumLayers.rank_bound Y G w cap k between)

#print axioms select
#print axioms different_gaps

end Erdos132.SelectiveHeightPalettes
