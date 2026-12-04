import W34PackingFamily

/-!
# Shared filtered-incidence counting tools

These helpers split atom tags and use the proved disjointness of a proper B3
block family. They do not assume any numerical coordinate or pair capacities.
-/

open scoped BigOperators

namespace W34IncidenceBasic

open W34MixedTriples W34PackingFamily

/-- Filtering a tagged disjoint sum splits into its two tag-specific filters. -/
theorem card_filter_disjSum
    {α β : Type*} (S : Finset α) (T : Finset β)
    (p : α ⊕ β → Prop) [DecidablePred p] :
    ((S.disjSum T).filter p).card =
      (S.filter (fun x => p (.inl x))).card +
        (T.filter (fun x => p (.inr x))).card := by
  classical
  have hEq :
      (S.disjSum T).filter p =
        (S.filter (fun x => p (.inl x))).disjSum
          (T.filter (fun x => p (.inr x))) := by
    ext a
    cases a <;> simp
  rw [hEq, Finset.card_disjSum]

/-- Disjoint block atoms give a filtered capacity bound inside the ambient universe. -/
theorem sum_filtered_block_cards_le
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (p : Atom → Prop) [DecidablePred p] :
    (∑ B ∈ F, ((blockAtoms B.1 B.2).filter p).card) ≤
      ((universeAtoms A).filter p).card := by
  have hpair : (↑F : Set Block).PairwiseDisjoint
      (fun B => (blockAtoms B.1 B.2).filter p) := by
    intro B hB B' hB' hne
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    exact Finset.disjoint_left.mp
      (blockAtoms_disjoint_of_ne hB3 (hF hB) (hF hB') hne)
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha').1
  have hSub :
      F.biUnion (fun B => (blockAtoms B.1 B.2).filter p) ⊆
        (universeAtoms A).filter p := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨B, hB, haB⟩
    rcases Finset.mem_filter.mp haB with ⟨haBlock, hp⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, hp⟩
    exact coveredAtoms_subset_universeAtoms hF
      (Finset.mem_biUnion.mpr ⟨B, hB, haBlock⟩)
  calc
    _ = (F.biUnion (fun B => (blockAtoms B.1 B.2).filter p)).card :=
      (Finset.card_biUnion hpair).symm
    _ ≤ _ := Finset.card_le_card hSub

end W34IncidenceBasic
