import W34PackingDeficits
import W34SignedPairCounts

/-!
# Actual signed-pair deficits

All four deficits are filters of the actual uncovered atom set. The identities
below expose raw block-role counts, so the later Gram assembly can import this
module without introducing a dependency on block-vector definitions.
-/

open scoped BigOperators

namespace W34PairDeficits

open W34MixedTriples W34Pruning W34PackingFamily W34PackingDeficits
open W34CoordinateIncidence W34SignedPairCounts

def ppDeficit (A : Finset ℕ) (F : Finset Block) (i j : ℕ) : ℕ :=
  ((uncoveredAtoms A F).filter
    (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)).card

def nnDeficit (A : Finset ℕ) (F : Finset Block) (i j : ℕ) : ℕ :=
  ((uncoveredAtoms A F).filter
    (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)).card

def pnDeficit (A : Finset ℕ) (F : Finset Block) (i j : ℕ) : ℕ :=
  ((uncoveredAtoms A F).filter
    (fun a => i ∈ positiveLabels a ∧ j ∈ negativeLabels a)).card

def npDeficit (A : Finset ℕ) (F : Finset Block) (i j : ℕ) : ℕ :=
  ((uncoveredAtoms A F).filter
    (fun a => i ∈ negativeLabels a ∧ j ∈ positiveLabels a)).card

/-- A positive-positive block capacity vanishes unless both labels have that role. -/
theorem block_positive_pair_conditional
    {P Q : Finset ℕ} {i j : ℕ} (hij : i ≠ j) (hcQ : Q.card = 3) :
    ((blockAtoms P Q).filter
      (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)).card =
        if i ∈ P ∧ j ∈ P then 3 else 0 := by
  by_cases hRole : i ∈ P ∧ j ∈ P
  · rw [if_pos hRole, card_block_positive_pair hRole.1 hRole.2 hij, hcQ]
  · rw [if_neg hRole]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haBlock, hi, hj⟩
    exact hRole ⟨(signedLabels_subset_block haBlock).1 hi,
      (signedLabels_subset_block haBlock).1 hj⟩

/-- A negative-negative block capacity vanishes unless both labels have that role. -/
theorem block_negative_pair_conditional
    {P Q : Finset ℕ} {i j : ℕ} (hij : i ≠ j) (hcP : P.card = 3) :
    ((blockAtoms P Q).filter
      (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)).card =
        if i ∈ Q ∧ j ∈ Q then 3 else 0 := by
  by_cases hRole : i ∈ Q ∧ j ∈ Q
  · rw [if_pos hRole, card_block_negative_pair hRole.1 hRole.2 hij, hcP]
  · rw [if_neg hRole]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haBlock, hi, hj⟩
    exact hRole ⟨(signedLabels_subset_block haBlock).2 hi,
      (signedLabels_subset_block haBlock).2 hj⟩

/-- An opposite-sign block capacity vanishes unless both specified roles occur. -/
theorem block_opposite_pair_conditional
    {P Q : Finset ℕ} (i j : ℕ) (hcP : P.card = 3) (hcQ : Q.card = 3) :
    ((blockAtoms P Q).filter
      (fun a => i ∈ positiveLabels a ∧ j ∈ negativeLabels a)).card =
        if i ∈ P ∧ j ∈ Q then 4 else 0 := by
  by_cases hRole : i ∈ P ∧ j ∈ Q
  · rw [if_pos hRole, card_block_opposite_pair hRole.1 hRole.2, hcP, hcQ]
  · rw [if_neg hRole]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haBlock, hi, hj⟩
    exact hRole ⟨(signedLabels_subset_block haBlock).1 hi,
      (signedLabels_subset_block haBlock).2 hj⟩

/-- Positive-positive deficit plus covered slots equals its ambient capacity. -/
theorem pp_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ppDeficit A F i j + 3 * (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)).card =
      A.card - 2 := by
  have h := filtered_deficit_identity hB3 hF
    (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)
  have hSum :
      (∑ B ∈ F, ((blockAtoms B.1 B.2).filter
        (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)).card) =
          3 * (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)).card := by
    calc
      _ = ∑ B ∈ F, if i ∈ B.1 ∧ j ∈ B.1 then 3 else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases mem_properBlocks.mp (hF hB) with ⟨_, _, _, hcQ, _, _⟩
        exact block_positive_pair_conditional hij hcQ
      _ = _ := sum_conditional_nat _ _ _
  rw [hSum, card_universe_positive_pair hi hj hij] at h
  exact h

/-- Negative-negative deficit plus covered slots equals its ambient capacity. -/
theorem nn_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    nnDeficit A F i j + 3 * (F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)).card =
      A.card - 2 := by
  have h := filtered_deficit_identity hB3 hF
    (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)
  have hSum :
      (∑ B ∈ F, ((blockAtoms B.1 B.2).filter
        (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)).card) =
          3 * (F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)).card := by
    calc
      _ = ∑ B ∈ F, if i ∈ B.2 ∧ j ∈ B.2 then 3 else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases mem_properBlocks.mp (hF hB) with ⟨_, _, hcP, _, _, _⟩
        exact block_negative_pair_conditional hij hcP
      _ = _ := sum_conditional_nat _ _ _
  rw [hSum, card_universe_negative_pair hi hj hij] at h
  exact h

/-- Positive-negative deficit plus covered slots equals its ambient capacity. -/
theorem pn_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    pnDeficit A F i j + 4 * (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card =
      2 * (A.card - 2) := by
  have h := filtered_deficit_identity hB3 hF
    (fun a => i ∈ positiveLabels a ∧ j ∈ negativeLabels a)
  have hSum :
      (∑ B ∈ F, ((blockAtoms B.1 B.2).filter
        (fun a => i ∈ positiveLabels a ∧ j ∈ negativeLabels a)).card) =
          4 * (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card := by
    calc
      _ = ∑ B ∈ F, if i ∈ B.1 ∧ j ∈ B.2 then 4 else 0 := by
        apply Finset.sum_congr rfl
        intro B hB
        rcases mem_properBlocks.mp (hF hB) with ⟨_, _, hcP, hcQ, _, _⟩
        exact block_opposite_pair_conditional i j hcP hcQ
      _ = _ := sum_conditional_nat _ _ _
  rw [hSum, card_universe_opposite_pair hi hj hij] at h
  exact h

/-- Negative-positive deficit is the reversed positive-negative identity. -/
theorem np_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    npDeficit A F i j + 4 * (F.filter (fun B => i ∈ B.2 ∧ j ∈ B.1)).card =
      2 * (A.card - 2) := by
  have h := pn_deficit_identity hB3 hF hj hi (Ne.symm hij)
  simpa only [npDeficit, pnDeficit, and_comm] using h

/-- Four signed pair roles partition the uncovered atoms containing both labels. -/
theorem pair_deficits_eq_underlying (A : Finset ℕ) (F : Finset Block) (i j : ℕ) :
    ppDeficit A F i j + nnDeficit A F i j +
      pnDeficit A F i j + npDeficit A F i j =
        ((uncoveredAtoms A F).filter
          (fun a => i ∈ atomLabels a ∧ j ∈ atomLabels a)).card := by
  simp only [ppDeficit, nnDeficit, pnDeficit, npDeficit,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have hDisj := signedLabels_disjoint_in_universe (uncoveredAtoms_subset_universe A F ha)
  have hI : ¬ (i ∈ positiveLabels a ∧ i ∈ negativeLabels a) :=
    fun h => Finset.disjoint_left.mp hDisj h.1 h.2
  have hJ : ¬ (j ∈ positiveLabels a ∧ j ∈ negativeLabels a) :=
    fun h => Finset.disjoint_left.mp hDisj h.1 h.2
  simp only [atomLabels_eq_union, Finset.mem_union]
  by_cases hiP : i ∈ positiveLabels a <;> by_cases hiN : i ∈ negativeLabels a <;>
    by_cases hjP : j ∈ positiveLabels a <;> by_cases hjN : j ∈ negativeLabels a <;> simp_all

/-- Removing the fixed label leaves exactly two other labels in each incident atom. -/
theorem sum_underlying_pair_degrees (A : Finset ℕ) (F : Finset Block) (i : ℕ) :
    (∑ j ∈ A.erase i,
      ((uncoveredAtoms A F).filter
        (fun a => i ∈ atomLabels a ∧ j ∈ atomLabels a)).card) =
          2 * uncoveredDegree A F i := by
  let X := (uncoveredAtoms A F).filter (fun a => i ∈ atomLabels a)
  have hSub : ∀ a ∈ X, (atomLabels a).erase i ⊆ A.erase i := by
    intro a ha j hj
    rcases Finset.mem_filter.mp ha with ⟨haUncovered, hi⟩
    rcases Finset.mem_erase.mp hj with ⟨hji, hjLabels⟩
    exact Finset.mem_erase.mpr ⟨hji,
      (atomLabels_mem_universe (uncoveredAtoms_subset_universe A F haUncovered)).1 hjLabels⟩
  have hCard : ∀ a ∈ X, ((atomLabels a).erase i).card = 2 := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haUncovered, hi⟩
    rw [Finset.card_erase_of_mem hi,
      (atomLabels_mem_universe (uncoveredAtoms_subset_universe A F haUncovered)).2]
  have hFilter (j : ℕ) (hj : j ∈ A.erase i) :
      X.filter (fun a => j ∈ (atomLabels a).erase i) =
        (uncoveredAtoms A F).filter
          (fun a => i ∈ atomLabels a ∧ j ∈ atomLabels a) := by
    ext a
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp only [X, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨ha, hi⟩, _, hj'⟩
      exact ⟨ha, hi, hj'⟩
    · rintro ⟨ha, hi, hj'⟩
      exact ⟨⟨ha, hi⟩, hji, hj'⟩
  calc
    _ = ∑ j ∈ A.erase i, (X.filter (fun a => j ∈ (atomLabels a).erase i)).card := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hFilter j hj]
    _ = X.card * 2 :=
      sum_incident_card (A.erase i) X (fun a => (atomLabels a).erase i) 2 hSub hCard
    _ = _ := Nat.mul_comm X.card 2

/-- The total signed-pair deficit at a fixed label is twice its uncovered degree. -/
theorem sum_pair_deficits (A : Finset ℕ) (F : Finset Block) (i : ℕ) :
    (∑ j ∈ A.erase i,
      (ppDeficit A F i j + nnDeficit A F i j +
        pnDeficit A F i j + npDeficit A F i j)) =
          2 * uncoveredDegree A F i := by
  calc
    _ = ∑ j ∈ A.erase i,
        ((uncoveredAtoms A F).filter
          (fun a => i ∈ atomLabels a ∧ j ∈ atomLabels a)).card := by
      apply Finset.sum_congr rfl
      intro j hj
      exact pair_deficits_eq_underlying A F i j
    _ = _ := sum_underlying_pair_degrees A F i

/-- The raw role-count formula that becomes an off-diagonal Gram entry. -/
theorem signed_role_count_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    (((F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)).card : ℝ) +
        ((F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)).card : ℝ) -
        ((F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card : ℝ) -
        ((F.filter (fun B => i ∈ B.2 ∧ j ∈ B.1)).card : ℝ)) =
      -((A.card - 2 : ℕ) : ℝ) / 3 -
        ((ppDeficit A F i j : ℝ) + (nnDeficit A F i j : ℝ)) / 3 +
        ((pnDeficit A F i j : ℝ) + (npDeficit A F i j : ℝ)) / 4 := by
  have hPP :
      (ppDeficit A F i j : ℝ) +
        3 * ((F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)).card : ℝ) =
          ((A.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast pp_deficit_identity hB3 hF hi hj hij
  have hNN :
      (nnDeficit A F i j : ℝ) +
        3 * ((F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)).card : ℝ) =
          ((A.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast nn_deficit_identity hB3 hF hi hj hij
  have hPN :
      (pnDeficit A F i j : ℝ) +
        4 * ((F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card : ℝ) =
          2 * ((A.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast pn_deficit_identity hB3 hF hi hj hij
  have hNP :
      (npDeficit A F i j : ℝ) +
        4 * ((F.filter (fun B => i ∈ B.2 ∧ j ∈ B.1)).card : ℝ) =
          2 * ((A.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast np_deficit_identity hB3 hF hi hj hij
  linarith

end W34PairDeficits
