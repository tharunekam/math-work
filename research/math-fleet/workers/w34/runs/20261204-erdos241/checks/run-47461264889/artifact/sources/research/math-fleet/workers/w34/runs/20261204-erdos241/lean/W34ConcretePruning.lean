import W34SignedPairCapacity
import W34CoordinateIncidence
import W34PackingNumerics

/-!
# Concrete all-good-block pruning

These definitions use the actual mixed-atom universe and the actual proper B3
block family. The retained family discards every block touching a bad label.
The resulting degree estimates supply the combinatorial input to the covariance
argument; the final covariance and energy assembly remain separate.
-/

open scoped BigOperators

namespace W34ConcretePruning

open W34MixedTriples W34Pruning W34PackingFamily W34SignedPairCapacity
open W34CoordinateIncidence W34PackingNumerics

/-- Atoms not covered by the chosen proper-block family. -/
def uncoveredAtoms (A : Finset ℕ) (F : Finset Block) : Finset Atom :=
  universeAtoms A \ coveredAtoms F

/-- The number of uncovered atoms incident to an underlying label. -/
def uncoveredDegree (A : Finset ℕ) (F : Finset Block) (i : ℕ) : ℕ :=
  ((uncoveredAtoms A F).filter (fun a => i ∈ atomLabels a)).card

/-- Labels exceeding the prescribed deficit threshold. -/
def badLabels (A : Finset ℕ) (F : Finset Block) : Finset ℕ :=
  A.filter (fun i => A.card ^ 2 < 10 * uncoveredDegree A F i)

/-- Only blocks with every label outside the bad set are retained. -/
def keptBlocks (F : Finset Block) (B : Finset ℕ) : Finset Block :=
  F.filter (fun C => Disjoint (C.1 ∪ C.2) B)

/-- The proper mixed-triple domain is monotone in the ambient label set. -/
theorem properDomain_mono {A A' : Finset ℕ} (hA : A ⊆ A') :
    properDomain A ⊆ properDomain A' := by
  intro z hz
  rcases mem_properDomain.mp hz with ⟨hx, hy, hc, hxy, hcx, hcy⟩
  exact mem_properDomain.mpr ⟨hA hx, hA hy, hA hc, hxy, hcx, hcy⟩

/-- The two-tag atom universe is monotone in its ambient set. -/
theorem universeAtoms_mono {A A' : Finset ℕ} (hA : A ⊆ A') :
    universeAtoms A ⊆ universeAtoms A' := by
  exact Finset.disjSum_mono (properDomain_mono hA) (properDomain_mono hA)

/-- Retained blocks are proper blocks on the smaller set, with the same signed sum. -/
theorem keptBlocks_subset_proper
    {A : Finset ℕ} {t : ℤ} {F : Finset Block}
    (hF : F ⊆ properBlocks A t) (B : Finset ℕ) :
    keptBlocks F B ⊆ properBlocks (A \ B) t := by
  intro C hC
  rcases Finset.mem_filter.mp hC with ⟨hCF, hGood⟩
  rcases mem_properBlocks.mp (hF hCF) with ⟨hP, hQ, hcP, hcQ, hPQ, hsum⟩
  apply mem_properBlocks.mpr
  refine ⟨?_, ?_, hcP, hcQ, hPQ, hsum⟩
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨hP hi, fun hiB =>
      Finset.disjoint_left.mp hGood (Finset.mem_union.mpr (Or.inl hi)) hiB⟩
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨hQ hi, fun hiB =>
      Finset.disjoint_left.mp hGood (Finset.mem_union.mpr (Or.inr hi)) hiB⟩

/-- The exact pruning loss follows from the actual nine-slot and signed-pair capacities. -/
theorem concrete_pruning_loss
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {B : Finset ℕ} (hB : B ⊆ A) {i : ℕ} (hi : i ∈ A \ B) :
    uncoveredDegree (A \ B) (keptBlocks F B) i ≤
      uncoveredDegree A F i + 15 * (A.card - 2) * B.card := by
  have hSupport : ∀ C ∈ F, ∀ a ∈ blockAtoms C.1 C.2,
      atomLabels a ⊆ C.1 ∪ C.2 :=
    fun _ _ _ ha => atomLabels_subset_block ha
  have hCap : ∀ C ∈ F,
      ((blockAtoms C.1 C.2).filter (fun a => i ∈ atomLabels a)).card ≤ 9 := by
    intro C hC
    rcases mem_properBlocks.mp (hF hC) with ⟨_, _, hcP, hcQ, hPQ, _⟩
    exact card_blockAtoms_coordinate_le i hPQ hcP hcQ
  have hPair : ∀ j ∈ B,
      3 * (F.filter (fun C => i ∈ C.1 ∪ C.2 ∧ j ∈ C.1 ∪ C.2)).card ≤
        5 * (A.card - 2) := by
    intro j hj
    apply underlying_pair_block_capacity hB3 hF (Finset.mem_sdiff.mp hi).1 (hB hj)
    intro hij
    apply (Finset.mem_sdiff.mp hi).2
    rw [hij]
    exact hj
  exact pruning_loss_from_pair_capacities
    (universeAtoms A) (universeAtoms (A \ B)) F
    (fun C => blockAtoms C.1 C.2) atomLabels (fun C => C.1 ∪ C.2)
    B i A.card (universeAtoms_mono Finset.sdiff_subset) hSupport hCap hPair

/-- The actual uncovered degrees make the set of bad labels small. -/
theorem badLabels_card_bound
    {A : Finset ℕ} {F : Finset Block} (hm : 0 < A.card)
    (hdeficit : ((uncoveredAtoms A F).card : ℝ) ≤ (A.card : ℝ) ^ 3 / 10000) :
    ((badLabels A F).card : ℝ) ≤ 3 * (A.card : ℝ) / 1000 := by
  have hTotalNat :
      (∑ i ∈ A, uncoveredDegree A F i) = 3 * (uncoveredAtoms A F).card :=
    sum_atom_degrees (show uncoveredAtoms A F ⊆ universeAtoms A from Finset.sdiff_subset)
  have hTotal :
      (∑ i ∈ A, (uncoveredDegree A F i : ℝ)) =
        3 * ((uncoveredAtoms A F).card : ℝ) := by
    exact_mod_cast hTotalNat
  have hmReal : 0 < (A.card : ℝ) := by exact_mod_cast hm
  have hBound := bad_card_bound A (fun i => (uncoveredDegree A F i : ℝ))
    (A.card : ℝ) ((uncoveredAtoms A F).card : ℝ) hmReal
    (fun _ _ => Nat.cast_nonneg _) hTotal hdeficit
  have hBadEq :
      badLabels A F =
        A.filter (fun i => (A.card : ℝ) ^ 2 / 10 < (uncoveredDegree A F i : ℝ)) := by
    ext i
    simp only [badLabels, Finset.mem_filter]
    constructor
    · rintro ⟨hi, hLarge⟩
      have hCast : (A.card : ℝ) ^ 2 < 10 * (uncoveredDegree A F i : ℝ) := by
        exact_mod_cast hLarge
      exact ⟨hi, by linarith⟩
    · rintro ⟨hi, hLarge⟩
      refine ⟨hi, ?_⟩
      have hCast : (A.card : ℝ) ^ 2 < 10 * (uncoveredDegree A F i : ℝ) := by
        linarith
      exact_mod_cast hCast
  rw [hBadEq]
  exact hBound

/-- A near-complete atom packing retains at least six labels and uniformly small deficits. -/
theorem concrete_pruning_estimates
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hm : 6 ≤ A.card)
    (hdeficit : ((uncoveredAtoms A F).card : ℝ) ≤ (A.card : ℝ) ^ 3 / 10000) :
    6 ≤ (A \ badLabels A F).card ∧
      keptBlocks F (badLabels A F) ⊆ properBlocks (A \ badLabels A F) t ∧
      ∀ i ∈ A \ badLabels A F,
        (uncoveredDegree (A \ badLabels A F) (keptBlocks F (badLabels A F)) i : ℝ) ≤
          ((A \ badLabels A F).card : ℝ) ^ 2 / 6 := by
  have hBsub : badLabels A F ⊆ A := Finset.filter_subset _ _
  have hBad := badLabels_card_bound (A := A) (F := F) (by omega) hdeficit
  have hBadNat : 1000 * (badLabels A F).card ≤ 3 * A.card := by
    have hCast : 1000 * ((badLabels A F).card : ℝ) ≤ 3 * (A.card : ℝ) := by
      linarith
    exact_mod_cast hCast
  have hSizeNat :
      (A \ badLabels A F).card + (badLabels A F).card = A.card :=
    Finset.card_sdiff_add_card_eq_card hBsub
  have hSize :
      ((A \ badLabels A F).card : ℝ) + ((badLabels A F).card : ℝ) =
        (A.card : ℝ) := by
    exact_mod_cast hSizeNat
  refine ⟨pruned_card_ge_six A.card (badLabels A F).card
    (A \ badLabels A F).card hm hBadNat hSizeNat,
      keptBlocks_subset_proper hF (badLabels A F), ?_⟩
  intro i hi
  have hOldNat : 10 * uncoveredDegree A F i ≤ A.card ^ 2 := by
    have hNot : ¬ A.card ^ 2 < 10 * uncoveredDegree A F i := by
      intro hLarge
      exact (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hLarge⟩)
    omega
  have hOld : (uncoveredDegree A F i : ℝ) ≤ (A.card : ℝ) ^ 2 / 10 := by
    have hCast : 10 * (uncoveredDegree A F i : ℝ) ≤ (A.card : ℝ) ^ 2 := by
      exact_mod_cast hOldNat
    linarith
  have hLoss := concrete_pruning_loss hB3 hF hBsub hi
  have hCost :
      15 * (A.card - 2) * (badLabels A F).card ≤
        15 * A.card * (badLabels A F).card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le A.card 2))
  have hLossNat :
      uncoveredDegree (A \ badLabels A F) (keptBlocks F (badLabels A F)) i ≤
        uncoveredDegree A F i + 15 * A.card * (badLabels A F).card :=
    hLoss.trans (add_le_add le_rfl hCost)
  have hLossReal :
      (uncoveredDegree (A \ badLabels A F) (keptBlocks F (badLabels A F)) i : ℝ) ≤
        (uncoveredDegree A F i : ℝ) +
          15 * (A.card : ℝ) * ((badLabels A F).card : ℝ) := by
    exact_mod_cast hLossNat
  apply pruned_degree_bound (A.card : ℝ) ((badLabels A F).card : ℝ)
    ((A \ badLabels A F).card : ℝ)
    (uncoveredDegree (A \ badLabels A F) (keptBlocks F (badLabels A F)) i : ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hBad hSize
  linarith

end W34ConcretePruning
