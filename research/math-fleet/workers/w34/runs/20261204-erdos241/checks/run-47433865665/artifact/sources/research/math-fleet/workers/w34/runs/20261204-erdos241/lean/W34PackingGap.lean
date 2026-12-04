import W34PairDeficits
import W34PackingVectors
import W34ConcretePruning

/-!
# The finite signed-packing gap for proper B3 blocks

The covariance obstruction is applied to actual block vectors and actual
uncovered-atom deficits. Pruning removes every block touching a bad label. The
result concerns exact integer signed sums and does not assert the Erdos 241
asymptotic or a corresponding theorem in a finite cyclic group.
-/

open scoped BigOperators

namespace W34PackingGap

open W34Signed W34MixedTriples W34Pruning W34PackingFamily W34PackingDeficits
open W34PairDeficits W34PackingVectors W34PackingNumerics

noncomputable def gram (F : Finset Block) (i j : ℕ) : ℝ :=
  ∑ B ∈ F, blockVector B i * blockVector B j

noncomputable def baseline (A : Finset ℕ) (i j : ℕ) : ℝ :=
  ((A.card : ℝ) - 2) / 3 * ((if i = j then (A.card : ℝ) else 0) - 1)

noncomputable def errorMatrix (A : Finset ℕ) (F : Finset Block) (i j : ℕ) : ℝ :=
  gram F i j - baseline A i j

/-- The actual Gram error is symmetric. -/
theorem errorMatrix_symm (A : Finset ℕ) (F : Finset Block) (i j : ℕ) :
    errorMatrix A F i j = errorMatrix A F j i := by
  have hGram : gram F i j = gram F j i := by
    apply Finset.sum_congr rfl
    intro B hB
    ring
  have hBase : baseline A i j = baseline A j i := by
    by_cases hij : i = j
    · subst j
      rfl
    · simp [baseline, hij, Ne.symm hij]
  unfold errorMatrix
  rw [hGram, hBase]

/-- The diagonal error is exactly minus one ninth of the uncovered degree. -/
theorem errorMatrix_diagonal
    {A : Finset ℕ} {t : ℤ} (hB3 : IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hsize : 2 ≤ A.card) {i : ℕ} (hi : i ∈ A) :
    errorMatrix A F i i = -(uncoveredDegree A F i : ℝ) / 9 := by
  unfold errorMatrix gram baseline
  rw [diagonal_deficit_identity hB3 hF hsize hi]
  simp only [ite_true]
  ring

/-- The off-diagonal error is the exact signed combination of four pair deficits. -/
theorem errorMatrix_off_diagonal
    {A : Finset ℕ} {t : ℤ} (hB3 : IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hsize : 2 ≤ A.card) {i j : ℕ}
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    errorMatrix A F i j =
      -((ppDeficit A F i j : ℝ) + (nnDeficit A F i j : ℝ)) / 3 +
        ((pnDeficit A F i j : ℝ) + (npDeficit A F i j : ℝ)) / 4 := by
  have hSub : ((A.card - 2 : ℕ) : ℝ) = (A.card : ℝ) - 2 := by
    norm_num [Nat.cast_sub hsize]
  unfold errorMatrix gram baseline
  rw [sum_blockVector_mul, signed_role_count_identity hB3 hF hi hj hij, hSub]
  simp only [if_neg hij]
  ring

/-- Double-counting pair deficits bounds every absolute row sum of the actual error. -/
theorem errorMatrix_row_bound
    {A : Finset ℕ} {t : ℤ} (hB3 : IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hsize : 2 ≤ A.card) {i : ℕ} (hi : i ∈ A) :
    (∑ j ∈ A, |errorMatrix A F i j|) ≤
      7 * (uncoveredDegree A F i : ℝ) / 9 := by
  apply row_error_from_deficits A (errorMatrix A F) i
    (uncoveredDegree A F i : ℝ)
    (fun j => (ppDeficit A F i j : ℝ) + (nnDeficit A F i j : ℝ) +
      (pnDeficit A F i j : ℝ) + (npDeficit A F i j : ℝ))
    hi (Nat.cast_nonneg _) (errorMatrix_diagonal hB3 hF hsize hi)
  · intro j hj
    have hjA := (Finset.mem_erase.mp hj).2
    have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    rw [errorMatrix_off_diagonal hB3 hF hsize hi hjA hij]
    exact mixed_pair_abs_bound _ _ _ _
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact_mod_cast sum_pair_deficits A F i

/-- Small actual degrees force enough retained blocks for the mean correction bound. -/
theorem block_count_of_small_degrees
    {A : Finset ℕ} {t : ℤ} (hB3 : IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hsize : 6 ≤ A.card)
    (hSmall : ∀ i ∈ A, (uncoveredDegree A F i : ℝ) ≤ (A.card : ℝ) ^ 2 / 6) :
    (A.card : ℝ) ^ 3 / 36 ≤ (F.card : ℝ) := by
  have hn : (6 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hsize
  have h1 : 1 ≤ A.card := by omega
  have h2 : 2 ≤ A.card := by omega
  have hTotal :
      (∑ i ∈ A, (uncoveredDegree A F i : ℝ)) =
        3 * ((uncoveredAtoms A F).card : ℝ) := by
    exact_mod_cast sum_uncoveredDegree A F
  have hDeficit := deficit_bound_from_degrees A
    (fun i => (uncoveredDegree A F i : ℝ))
    ((uncoveredAtoms A F).card : ℝ) hTotal hSmall
  have hCover :
      ((uncoveredAtoms A F).card : ℝ) + 18 * (F.card : ℝ) =
        (A.card : ℝ) * ((A.card - 1 : ℕ) : ℝ) * ((A.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast W34PackingDeficits.uncovered_card_identity hB3 hF
  rw [Nat.cast_sub h1, Nat.cast_sub h2] at hCover
  norm_num at hCover
  apply block_count_from_deficit (A.card : ℝ) (F.card : ℝ)
    ((uncoveredAtoms A F).card : ℝ) hn _ hDeficit
  linarith

/-- Actual block vectors cannot have uniformly small uncovered degrees. -/
theorem small_degrees_impossible
    {A : Finset ℕ} {t : ℤ} (hB3 : IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hsize : 6 ≤ A.card)
    (hSmall : ∀ i ∈ A, (uncoveredDegree A F i : ℝ) ≤ (A.card : ℝ) ^ 2 / 6) :
    False := by
  have h2 : 2 ≤ A.card := by omega
  have hcount := block_count_of_small_degrees hB3 hF hsize hSmall
  apply W34Covariance.packing_covariance_contradiction
    A F blockVector (errorMatrix A F) (centeredLabel A) (t : ℝ)
    hsize hcount (centeredLabel_sum (by omega)) (centeredLabel_sum_sq_pos h2)
  · intro i hi j hj
    exact errorMatrix_symm A F i j
  · intro i hi
    have hRow := errorMatrix_row_bound hB3 hF h2 hi
    have hDegree := hSmall i hi
    linarith
  · intro i hi
    have hMean := mean_abs_le_degree hB3 hF hi
    have hDegree := hSmall i hi
    linarith
  · intro i hi j hj
    dsimp only [errorMatrix, gram, baseline]
    ring
  · intro B hB
    exact blockVector_centered_dot (hF hB)

/-- Any proper B3 block family has more than m^3/10000 uncovered atoms. -/
theorem deficit_exceeds_cubic_threshold
    {A : Finset ℕ} {t : ℤ} (hB3 : IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hsize : 6 ≤ A.card) :
    (A.card : ℝ) ^ 3 / 10000 < ((uncoveredAtoms A F).card : ℝ) := by
  by_contra hNot
  have hDeficit : ((uncoveredAtoms A F).card : ℝ) ≤ (A.card : ℝ) ^ 3 / 10000 := by
    linarith
  obtain ⟨hRetained, hProper, hDegrees⟩ :=
    W34ConcretePruning.concrete_pruning_estimates hB3 hF hsize hDeficit
  have hB3Retained : IsB3 (A \ W34ConcretePruning.badLabels A F) := by
    intro m₁ m₂ hc₁ hc₂ hs₁ hs₂ hsum
    exact hB3 m₁ m₂ hc₁ hc₂
      (fun x hx => (Finset.mem_sdiff.mp (hs₁ x hx)).1)
      (fun x hx => (Finset.mem_sdiff.mp (hs₂ x hx)).1) hsum
  exact small_degrees_impossible hB3Retained hProper hRetained hDegrees

/-- A strict coefficient gap for proper blocks with one exact integer signed sum. -/
theorem proper_block_gap
    {A : Finset ℕ} {t : ℤ} (hB3 : IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hsize : 6 ≤ A.card) :
    18 * (F.card : ℝ) <
      (1 - 1 / 10000 : ℝ) *
        (A.card : ℝ) * ((A.card : ℝ) - 1) * ((A.card : ℝ) - 2) := by
  have hDeficit := deficit_exceeds_cubic_threshold hB3 hF hsize
  have hn : (6 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hsize
  have hn0 : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have h1 : 1 ≤ A.card := by omega
  have h2 : 2 ≤ A.card := by omega
  have hCover :
      ((uncoveredAtoms A F).card : ℝ) + 18 * (F.card : ℝ) =
        (A.card : ℝ) * ((A.card - 1 : ℕ) : ℝ) * ((A.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast W34PackingDeficits.uncovered_card_identity hB3 hF
  rw [Nat.cast_sub h1, Nat.cast_sub h2] at hCover
  norm_num at hCover
  have hCubic :
      (A.card : ℝ) * ((A.card : ℝ) - 1) * ((A.card : ℝ) - 2) ≤
        (A.card : ℝ) ^ 3 := by
    have h := mul_nonneg hn0 (show 0 ≤ 3 * (A.card : ℝ) - 2 by linarith)
    nlinarith
  nlinarith

end W34PackingGap
