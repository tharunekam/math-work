import DisjointNormalizedPhysicalWords

namespace E138Regularity.Straightening
open Finset Classical
open scoped BigOperators

/-- Weighted sums of any supported physical signal can be split across
all signed words without a multiplicity factor or missing a boundary
point. The evaluated terminal coordinate may depend arbitrarily on j. -/
theorem sum_over_normalized_words {M : Type*} [AddCommMonoid M]
    (levels : List PositivePhysicalLevel) (W : ℕ) (x : ℕ → ℤ) (low high : ℤ) (weight : ℕ → M) :
    (∑ ns ∈ physicalLiftCandidates levels.length, ∑ j ∈ range W,
      if NormalizedPhysicalWord levels (x j) low high ns then weight j else 0) =
      ∑ j ∈ range W, if PhysicalLevelsSupported levels (x j) ∧
        low≤originalFinalValue levels (x j) ∧ originalFinalValue levels (x j)≤high then weight j else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases keep : PhysicalLevelsSupported levels (x j) ∧
      low≤originalFinalValue levels (x j) ∧ originalFinalValue levels (x j)≤high
  · obtain ⟨ns,⟨member,cell⟩,unique⟩ := (unique_normalized_candidate_iff _ _ _ _).mpr keep
    rw [if_pos keep]
    calc
      _ = if NormalizedPhysicalWord levels (x j) low high ns then weight j else 0 := by
        apply Finset.sum_eq_single ns
        · intro other present different
          exact if_neg (fun otherCell => different (unique other ⟨present,otherCell⟩))
        · intro missing
          exact (missing member).elim
      _ = _ := if_pos cell
  · rw [if_neg keep]
    apply Finset.sum_eq_zero
    intro ns _
    exact if_neg (fun cell => keep ((normalized_physical_word_exact _ _ _ _ _).mp cell).2)

/-- The individual fibers of the exact weighted identity are ordinary
closed intervals whenever the input coordinate is affine. -/
theorem normalized_physical_word_interval (levels : List PositivePhysicalLevel) (W : ℕ) (ns : List ℤ)
    (l : OrdinarySignedLine) (low high : ℤ) :
    let S := (range W).filter (fun j => NormalizedPhysicalWord levels (l.atIndex (j:ℤ)) low high ns)
    S=∅ ∨ ∃ u v : ℕ, u≤v ∧ v<W ∧ S=Icc u v := by
  classical
  intro S
  by_cases len : levels.length=ns.length
  · simpa only [S,NormalizedPhysicalWord,len,true_and] using
      normalized_signed_word_interval W (levels.zip ns) l low high
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j present
    exact len ((mem_filter.mp present).2.1)

end E138Regularity.Straightening
