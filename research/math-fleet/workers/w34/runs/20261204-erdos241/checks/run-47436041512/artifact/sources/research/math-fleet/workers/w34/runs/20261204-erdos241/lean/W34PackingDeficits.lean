import W34CoordinateIncidence

/-!
# Exact deficits of a proper B3 block family

This module double-counts the actual uncovered atoms. Its identities connect
coordinate deficits to positive, negative, and unsigned block incidences.
-/

open scoped BigOperators

namespace W34PackingDeficits

open W34MixedTriples W34PackingFamily W34Pruning W34CoordinateIncidence

def uncoveredAtoms (A : Finset ℕ) (F : Finset Block) : Finset Atom :=
  universeAtoms A \ coveredAtoms F

def uncoveredDegree (A : Finset ℕ) (F : Finset Block) (i : ℕ) : ℕ :=
  ((uncoveredAtoms A F).filter (fun a => i ∈ atomLabels a)).card

def positiveDeficit (A : Finset ℕ) (F : Finset Block) (i : ℕ) : ℕ :=
  ((uncoveredAtoms A F).filter (fun a => i ∈ positiveLabels a)).card

def negativeDeficit (A : Finset ℕ) (F : Finset Block) (i : ℕ) : ℕ :=
  ((uncoveredAtoms A F).filter (fun a => i ∈ negativeLabels a)).card

theorem uncoveredAtoms_subset_universe (A : Finset ℕ) (F : Finset Block) :
    uncoveredAtoms A F ⊆ universeAtoms A :=
  Finset.sdiff_subset

theorem uncoveredDegree_eq_add (A : Finset ℕ) (F : Finset Block) (i : ℕ) :
    uncoveredDegree A F i = positiveDeficit A F i + negativeDeficit A F i := by
  exact card_coordinate_eq_add (uncoveredAtoms A F) i
    (fun _ ha => signedLabels_disjoint_in_universe
      (uncoveredAtoms_subset_universe A F ha))

theorem sum_uncoveredDegree (A : Finset ℕ) (F : Finset Block) :
    (∑ i ∈ A, uncoveredDegree A F i) = 3 * (uncoveredAtoms A F).card := by
  exact W34Pruning.sum_atom_degrees (uncoveredAtoms_subset_universe A F)

theorem uncovered_card_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t) :
    (uncoveredAtoms A F).card + 18 * F.card =
      A.card * (A.card - 1) * (A.card - 2) :=
  W34PackingFamily.uncovered_card_identity hB3 hF

theorem covered_filter_card
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (p : Atom → Prop) [DecidablePred p] :
    ((coveredAtoms F).filter p).card =
      ∑ B ∈ F, ((blockAtoms B.1 B.2).filter p).card := by
  have hEq : (coveredAtoms F).filter p =
      F.biUnion (fun B => (blockAtoms B.1 B.2).filter p) := by
    ext a
    simp only [Finset.mem_filter, coveredAtoms, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨B, hB, ha⟩, hp⟩
      exact ⟨B, hB, ha, hp⟩
    · rintro ⟨B, hB, ha, hp⟩
      exact ⟨⟨B, hB, ha⟩, hp⟩
  have hpair : (↑F : Set Block).PairwiseDisjoint
      (fun B => (blockAtoms B.1 B.2).filter p) := by
    intro B hB B' hB' hne
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    exact Finset.disjoint_left.mp
      (blockAtoms_disjoint_of_ne hB3 (hF hB) (hF hB') hne)
      (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha').1
  rw [hEq, Finset.card_biUnion hpair]

theorem filtered_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (p : Atom → Prop) [DecidablePred p] :
    ((uncoveredAtoms A F).filter p).card +
        (∑ B ∈ F, ((blockAtoms B.1 B.2).filter p).card) =
      ((universeAtoms A).filter p).card := by
  have hSub : (coveredAtoms F).filter p ⊆ (universeAtoms A).filter p := by
    intro a ha
    exact Finset.mem_filter.mpr
      ⟨coveredAtoms_subset_universeAtoms hF (Finset.mem_filter.mp ha).1,
        (Finset.mem_filter.mp ha).2⟩
  have hEq : (uncoveredAtoms A F).filter p =
      (universeAtoms A).filter p \ (coveredAtoms F).filter p := by
    ext a
    simp only [uncoveredAtoms, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hEq, ← covered_filter_card hB3 hF p]
  exact Finset.card_sdiff_add_card_eq_card hSub

theorem sum_conditional_nat
    {α : Type*} (F : Finset α) (p : α → Prop) [DecidablePred p] (k : ℕ) :
    (∑ a ∈ F, if p a then k else 0) = k * (F.filter p).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hp : p a <;> simp [hp]

theorem coordinate_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i : ℕ} (hi : i ∈ A) :
    uncoveredDegree A F i +
        9 * (F.filter (fun B => i ∈ B.1 ∪ B.2)).card =
      3 * (A.card - 1) * (A.card - 2) := by
  have h := filtered_deficit_identity hB3 hF (fun a => i ∈ atomLabels a)
  have hSum :
      (∑ B ∈ F, ((blockAtoms B.1 B.2).filter (fun a => i ∈ atomLabels a)).card) =
        9 * (F.filter (fun B => i ∈ B.1 ∪ B.2)).card := by
    calc
      _ = ∑ B ∈ F, if i ∈ B.1 ∪ B.2 then 9 else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases mem_properBlocks.mp (hF hB) with ⟨_, _, hcP, hcQ, hPQ, _⟩
        exact card_blockAtoms_coordinate i hPQ hcP hcQ
      _ = _ := sum_conditional_nat _ _ _
  rw [hSum, card_universeAtoms_coordinate hi] at h
  exact h

theorem positive_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i : ℕ} (hi : i ∈ A) :
    2 * positiveDeficit A F i +
        18 * (F.filter (fun B => i ∈ B.1)).card =
      3 * (A.card - 1) * (A.card - 2) := by
  have h := filtered_deficit_identity hB3 hF (fun a => i ∈ positiveLabels a)
  have hSum :
      (∑ B ∈ F, ((blockAtoms B.1 B.2).filter (fun a => i ∈ positiveLabels a)).card) =
        9 * (F.filter (fun B => i ∈ B.1)).card := by
    calc
      _ = ∑ B ∈ F, if i ∈ B.1 then 9 else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases mem_properBlocks.mp (hF hB) with ⟨_, _, hcP, hcQ, _, _⟩
        simp [card_blockAtoms_positive, hcP, hcQ]
      _ = _ := sum_conditional_nat _ _ _
  rw [hSum] at h
  have hu := twice_card_universeAtoms_positive hi
  change ((uncoveredAtoms A F).filter (fun a => i ∈ positiveLabels a)).card +
    9 * (F.filter (fun B => i ∈ B.1)).card = _ at h
  change 2 * ((uncoveredAtoms A F).filter (fun a => i ∈ positiveLabels a)).card +
    18 * (F.filter (fun B => i ∈ B.1)).card = _
  omega

theorem negative_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i : ℕ} (hi : i ∈ A) :
    2 * negativeDeficit A F i +
        18 * (F.filter (fun B => i ∈ B.2)).card =
      3 * (A.card - 1) * (A.card - 2) := by
  have h := filtered_deficit_identity hB3 hF (fun a => i ∈ negativeLabels a)
  have hSum :
      (∑ B ∈ F, ((blockAtoms B.1 B.2).filter (fun a => i ∈ negativeLabels a)).card) =
        9 * (F.filter (fun B => i ∈ B.2)).card := by
    calc
      _ = ∑ B ∈ F, if i ∈ B.2 then 9 else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases mem_properBlocks.mp (hF hB) with ⟨_, _, hcP, hcQ, _, _⟩
        simp [card_blockAtoms_negative, hcP, hcQ]
      _ = _ := sum_conditional_nat _ _ _
  rw [hSum] at h
  have hu := twice_card_universeAtoms_negative hi
  change ((uncoveredAtoms A F).filter (fun a => i ∈ negativeLabels a)).card +
    9 * (F.filter (fun B => i ∈ B.2)).card = _ at h
  change 2 * ((uncoveredAtoms A F).filter (fun a => i ∈ negativeLabels a)).card +
    18 * (F.filter (fun B => i ∈ B.2)).card = _
  omega

end W34PackingDeficits
