import W34Pruning
import W34PairIncidence
import W34IncidenceBasic

/-!
# Exact signed-pair atom capacities

The tags are kept separate throughout: a same-sign pair uses three atoms in a
proper block, and an opposite-sign pair uses four. Ambient capacities are counted
from the actual strict-pair Sigma representation, including erasures.
-/

open scoped BigOperators

namespace W34SignedPairCounts

open W34MixedTriples W34Pruning W34PairIncidence W34IncidenceBasic

/-- Strictly sorted pairs containing both specified labels. -/
def bothPairs (A : Finset ℕ) (i j : ℕ) : Finset (ℕ × ℕ) :=
  (strictPairs A).filter
    (fun p => i ∈ ({p.1, p.2} : Finset ℕ) ∧ j ∈ ({p.1, p.2} : Finset ℕ))

/-- Two distinct prescribed labels determine exactly one strictly sorted pair. -/
theorem bothPairs_eq_singleton_of_lt
    {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) :
    bothPairs A i j = {(i, j)} := by
  ext p
  rcases p with ⟨a, b⟩
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hiP, hjP⟩
    rcases Finset.mem_filter.mp hpS with ⟨hpA, hab⟩
    rcases Finset.mem_product.mp hpA with ⟨ha, hb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiP hjP
    dsimp only at hab hiP hjP
    apply Finset.mem_singleton.mpr
    exact Prod.ext (by omega) (by omega)
  · intro hp
    have hpEq := Finset.mem_singleton.mp hp
    rcases Prod.mk.inj hpEq with ⟨rfl, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩, ?_, ?_⟩
    · simp
    · simp

/-- The same pair count is zero if either label is absent. -/
theorem card_bothPairs {A : Finset ℕ} {i j : ℕ} (hij : i ≠ j) :
    (bothPairs A i j).card = if i ∈ A ∧ j ∈ A then 1 else 0 := by
  by_cases hmem : i ∈ A ∧ j ∈ A
  · rw [if_pos hmem]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [bothPairs_eq_singleton_of_lt hmem.1 hmem.2 hlt]
      simp
    · have hSwap : bothPairs A i j = bothPairs A j i := by
        ext p
        simp only [bothPairs, Finset.mem_filter]
        tauto
      rw [hSwap, bothPairs_eq_singleton_of_lt hmem.2 hmem.1 hgt]
      simp
  · rw [if_neg hmem]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hiP, hjP⟩
    rcases Finset.mem_filter.mp hpS with ⟨hpA, hlt⟩
    rcases Finset.mem_product.mp hpA with ⟨ha, hb⟩
    apply hmem
    constructor
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hiP
      rcases hiP with hiP | hiP
      · exact hiP.symm ▸ ha
      · exact hiP.symm ▸ hb
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hjP
      rcases hjP with hjP | hjP
      · exact hjP.symm ▸ ha
      · exact hjP.symm ▸ hb

/-- The coordinate-set version of the already proved incident-pair count. -/
theorem card_pair_contains {A : Finset ℕ} {i : ℕ} (hi : i ∈ A) :
    ((strictPairs A).filter (fun p => i ∈ ({p.1, p.2} : Finset ℕ))).card =
      A.card - 1 := by
  have hEq :
      (strictPairs A).filter (fun p => i ∈ ({p.1, p.2} : Finset ℕ)) =
        incidentPairs A i := by
    ext p
    simp [incidentPairs, eq_comm]
  rw [hEq, card_incidentPairs_of_mem hi]

/-- A singleton coordinate cannot contain two distinct labels. -/
theorem card_singleton_double_filter (X : Finset Triple) {i j : ℕ} (hij : i ≠ j) :
    (X.filter (fun z => i = z.1 ∧ j = z.1)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h := (Finset.mem_filter.mp hz).2
  exact hij (h.1.trans h.2.symm)

/-- Fixing the singleton coordinate leaves precisely one Sigma fiber. -/
theorem card_sigma_pair_singleton
    (S : Finset ℕ) (fib : ℕ → Finset (ℕ × ℕ)) (i j : ℕ) (hj : j ∈ S) :
    ((S.sigma fib).filter
      (fun z => i ∈ ({z.2.1, z.2.2} : Finset ℕ) ∧ j = z.1)).card =
        ((fib j).filter (fun p => i ∈ ({p.1, p.2} : Finset ℕ))).card := by
  rw [Finset.filter_sigma, Finset.card_sigma, Finset.sum_eq_single j]
  · simp
  · intro c hc hcj
    simp [Ne.symm hcj]
  · intro hjNot
    exact (hjNot hj).elim

/-- Each eligible singleton carries the unique pair of two prescribed labels. -/
theorem card_blockDomain_both (P Q : Finset ℕ) (i j : ℕ) :
    ((blockDomain P Q).filter
      (fun z => i ∈ ({z.2.1, z.2.2} : Finset ℕ) ∧
        j ∈ ({z.2.1, z.2.2} : Finset ℕ))).card =
          Q.card * (bothPairs P i j).card := by
  rw [blockDomain, Finset.filter_sigma, Finset.card_sigma]
  exact Finset.sum_const_nat (fun _ _ => rfl)

/-- Split the two positive roles using membership extensionality, independent of decision instances. -/
theorem positive_pair_tag_split (L R : Finset Triple) (i j : ℕ) :
    ((L.disjSum R).filter
      (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)).card =
        (L.filter (fun z => i ∈ ({z.2.1, z.2.2} : Finset ℕ) ∧
          j ∈ ({z.2.1, z.2.2} : Finset ℕ))).card +
        (R.filter (fun z => i = z.1 ∧ j = z.1)).card := by
  rw [card_filter_disjSum]
  apply congrArg₂ Nat.add
  · apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, positiveLabels]
    exact ⟨Finset.mem_filter.mp, Finset.mem_filter.mpr⟩
  · apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, positiveLabels, Finset.mem_singleton]

/-- Split the two negative roles using membership extensionality, independent of decision instances. -/
theorem negative_pair_tag_split (L R : Finset Triple) (i j : ℕ) :
    ((L.disjSum R).filter
      (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)).card =
        (L.filter (fun z => i = z.1 ∧ j = z.1)).card +
        (R.filter (fun z => i ∈ ({z.2.1, z.2.2} : Finset ℕ) ∧
          j ∈ ({z.2.1, z.2.2} : Finset ℕ))).card := by
  rw [card_filter_disjSum]
  apply congrArg₂ Nat.add
  · apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, negativeLabels, Finset.mem_singleton]
  · apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, negativeLabels]
    exact ⟨Finset.mem_filter.mp, Finset.mem_filter.mpr⟩

/-- Two positive labels use the singleton choices from the negative part. -/
theorem card_block_positive_pair
    {P Q : Finset ℕ} {i j : ℕ} (hi : i ∈ P) (hj : j ∈ P) (hij : i ≠ j) :
    ((blockAtoms P Q).filter
      (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)).card = Q.card := by
  rw [blockAtoms, positive_pair_tag_split, card_blockDomain_both, card_singleton_double_filter _ hij, card_bothPairs hij]
  simp [hi, hj]

/-- Two negative labels use the singleton choices from the positive part. -/
theorem card_block_negative_pair
    {P Q : Finset ℕ} {i j : ℕ} (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) :
    ((blockAtoms P Q).filter
      (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)).card = P.card := by
  rw [blockAtoms, negative_pair_tag_split, card_singleton_double_filter _ hij, card_blockDomain_both, card_bothPairs hij]
  simp [hi, hj]

/-- An opposite-sign pair can choose either of its two further labels. -/
theorem card_block_opposite_pair
    {P Q : Finset ℕ} {i j : ℕ} (hi : i ∈ P) (hj : j ∈ Q) :
    ((blockAtoms P Q).filter
      (fun a => i ∈ positiveLabels a ∧ j ∈ negativeLabels a)).card =
        (P.card - 1) + (Q.card - 1) := by
  have hL :
      ((blockDomain P Q).filter
        (fun z => i ∈ ({z.2.1, z.2.2} : Finset ℕ) ∧ j = z.1)).card =
          P.card - 1 := by
    rw [blockDomain, card_sigma_pair_singleton Q (fun _ => strictPairs P) i j hj]
    exact card_pair_contains hi
  have hR :
      ((blockDomain Q P).filter
        (fun z => i = z.1 ∧ j ∈ ({z.2.1, z.2.2} : Finset ℕ))).card =
          Q.card - 1 := by
    have h := card_sigma_pair_singleton P (fun _ => strictPairs Q) j i hi
    rw [card_pair_contains hj] at h
    simpa only [blockDomain, and_comm] using h
  rw [blockAtoms, card_filter_disjSum]
  simp only [positiveLabels, negativeLabels, Finset.mem_singleton]
  rw [hL, hR]

/-- In the ambient domain the singleton must avoid both prescribed pair labels. -/
theorem card_properDomain_both
    {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ((properDomain A).filter
      (fun z => i ∈ ({z.2.1, z.2.2} : Finset ℕ) ∧
        j ∈ ({z.2.1, z.2.2} : Finset ℕ))).card = A.card - 2 := by
  rw [properDomain, Finset.filter_sigma, Finset.card_sigma]
  have hFilter :
      A.filter (fun c => i ≠ c ∧ j ≠ c) = (A.erase i).erase j := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hc, hic, hjc⟩
      exact ⟨Ne.symm hjc, Ne.symm hic, hc⟩
    · rintro ⟨hcj, hci, hc⟩
      exact ⟨hc, Ne.symm hci, Ne.symm hcj⟩
  calc
    _ = ∑ c ∈ A, if i ≠ c ∧ j ≠ c then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      change (bothPairs (A.erase c) i j).card = _
      rw [card_bothPairs hij]
      simp only [Finset.mem_erase, hi, hj, and_true]
    _ = (A.filter (fun c => i ≠ c ∧ j ≠ c)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ((A.erase i).erase j).card := by rw [hFilter]
    _ = A.card - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩),
        Finset.card_erase_of_mem hi]
      omega

/-- The ambient capacity of a specified positive-positive pair is m-2. -/
theorem card_universe_positive_pair
    {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ((universeAtoms A).filter
      (fun a => i ∈ positiveLabels a ∧ j ∈ positiveLabels a)).card = A.card - 2 := by
  rw [universeAtoms, positive_pair_tag_split, card_properDomain_both hi hj hij, card_singleton_double_filter _ hij, Nat.add_zero]

/-- The ambient capacity of a specified negative-negative pair is m-2. -/
theorem card_universe_negative_pair
    {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ((universeAtoms A).filter
      (fun a => i ∈ negativeLabels a ∧ j ∈ negativeLabels a)).card = A.card - 2 := by
  rw [universeAtoms, negative_pair_tag_split, card_singleton_double_filter _ hij, card_properDomain_both hi hj hij, Nat.zero_add]

/-- The ambient capacity of a specified opposite-sign pair is 2(m-2). -/
theorem card_universe_opposite_pair
    {A : Finset ℕ} {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    ((universeAtoms A).filter
      (fun a => i ∈ positiveLabels a ∧ j ∈ negativeLabels a)).card =
        2 * (A.card - 2) := by
  have hL :
      ((properDomain A).filter
        (fun z => i ∈ ({z.2.1, z.2.2} : Finset ℕ) ∧ j = z.1)).card =
          A.card - 2 := by
    rw [properDomain,
      card_sigma_pair_singleton A (fun c => strictPairs (A.erase c)) i j hj,
      card_pair_contains (Finset.mem_erase.mpr ⟨hij, hi⟩),
      Finset.card_erase_of_mem hj]
    omega
  have hR :
      ((properDomain A).filter
        (fun z => i = z.1 ∧ j ∈ ({z.2.1, z.2.2} : Finset ℕ))).card =
          A.card - 2 := by
    have h := card_sigma_pair_singleton A (fun c => strictPairs (A.erase c)) j i hi
    rw [card_pair_contains (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩),
      Finset.card_erase_of_mem hi] at h
    have hsub : A.card - 1 - 1 = A.card - 2 := by omega
    rw [hsub] at h
    simpa only [properDomain, and_comm] using h
  rw [universeAtoms, card_filter_disjSum]
  simp only [positiveLabels, negativeLabels, Finset.mem_singleton]
  rw [hL, hR]
  omega

end W34SignedPairCounts
