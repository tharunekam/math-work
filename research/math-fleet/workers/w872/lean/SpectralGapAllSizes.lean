import Turnpike
import UnorderedMissingPairs

/-! # Missing differences of sets outside every signed translate

Deleting the smaller endpoint of each missing pair produces a clique. Exact
turnpike reconstruction and the cut bound then give the gap at every size.
-/

open scoped BigOperators

namespace W872SpectralGapAllSizes

open W34Signed W34Difference W872Turnpike W872StabilityReconstruction
  W872UnorderedMissingPairs W872AnchorCoverCount

/-- At most one deletion per missing unordered pair suffices to recover a copy. -/
theorem card_le_overlap_add_missing {A : Finset ℕ} {B : Finset ℤ}
    (hA : IsB3 A) (hne : A.Nonempty) :
    B.card ≤ maxOverlap A B + unorderedCount A B := by
  classical
  let row (x : ℤ) := B.filter (fun y => x < y ∧ bad A x y)
  let F := B.filter (fun x => 0 < (row x).card)
  let C := B \ F
  have hFB : F ⊆ B := Finset.filter_subset _ _
  have hF : F.card ≤ unorderedCount A B := by
    calc
      F.card = ∑ _x ∈ F, (1 : ℕ) := by simp
      _ = ∑ x ∈ B, (if 0 < (row x).card then 1 else 0 : ℕ) := by
        dsimp only [F]
        rw [Finset.sum_filter]
      _ ≤ ∑ x ∈ B, (row x).card := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs <;> omega
      _ = unorderedCount A B := rfl
  have noForward {x y : ℤ} (hx : x ∈ C) (hy : y ∈ B) (hlt : x < y) :
      x - y ∈ differenceSet A := by
    by_contra hbad
    have hyRow : y ∈ row x := Finset.mem_filter.mpr ⟨hy, hlt, hbad⟩
    have hpos := Finset.card_pos.mpr (show (row x).Nonempty from ⟨y, hyRow⟩)
    have hxF : x ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hpos⟩
    exact (Finset.mem_sdiff.mp hx).2 hxF
  have hgood : ∀ x ∈ C, ∀ y ∈ C, x - y ∈ differenceSet A := by
    intro x hx y hy
    rcases lt_trichotomy x y with h | h | h
    · exact noForward hx (Finset.mem_sdiff.mp hy).1 h
    · subst y
      obtain ⟨a, ha⟩ := hne
      exact mem_differenceSet.mpr ⟨a, ha, a, ha, by omega⟩
    · exact (difference_mem_swap (A := A) (x := y) (y := x)).mp
        (noForward hy (Finset.mem_sdiff.mp hx).1 h)
  have leBest {L : Finset ℤ} (hL : IsCopy A L) (hCL : C ⊆ L) :
      C.card ≤ maxOverlap A B := by
    have hs : C ⊆ B ∩ L := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hCL hx⟩
    exact (Finset.card_le_card hs).trans (card_inter_le_maxOverlap hL)
  have hC : C.card ≤ maxOverlap A B := by
    by_cases hc : C.Nonempty
    · obtain ⟨t, h | h⟩ := turnpike_containment hA hc hgood
      · exact leBest ⟨t, Or.inl rfl⟩ h
      · exact leBest ⟨t, Or.inr rfl⟩ h
    · simp [Finset.not_nonempty_iff_eq_empty.mp hc]
  have hcCard : C.card = B.card - F.card := Finset.card_sdiff_of_subset hFB
  omega

/-- A positive overlap defect forces at least |B|−3 missing pairs.
Natural subtraction includes the cases |B| ≤ 3. -/
theorem gap_of_overlap_lt_card {A : Finset ℕ} {B : Finset ℤ}
    (hA : IsB3 A) (hne : A.Nonempty) (hmiss : maxOverlap A B < B.card) :
    B.card - 3 ≤ unorderedCount A B := by
  by_cases hk : maxOverlap A B ≤ 2
  · have hc := card_le_overlap_add_missing (B := B) hA hne
    omega
  · have hstep : maxOverlap A B + 1 ≤ B.card := by omega
    have hthree : 3 ≤ maxOverlap A B := by omega
    have hstepR : (maxOverlap A B : ℝ) + 1 ≤ (B.card : ℝ) := by exact_mod_cast hstep
    have hthreeR : (3 : ℝ) ≤ maxOverlap A B := by exact_mod_cast hthree
    have hcut := best_cut_bound (B := B) hA
    rw [missingPairs_eq_unordered hne B] at hcut
    have hprod := mul_nonneg (show 0 ≤ (B.card : ℝ) - maxOverlap A B - 1 by linarith only [hstepR])
      (sub_nonneg.mpr hthreeR)
    have hreal : (B.card : ℝ) ≤ (unorderedCount A B : ℝ) + 3 := by
      nlinarith only [hcut, hprod]
    have hnat : B.card ≤ unorderedCount A B + 3 := by exact_mod_cast hreal
    omega

/-- Geometric form of the all-sizes gap, with no error-density hypothesis. -/
theorem gap_of_no_containing_copy {A : Finset ℕ} {B : Finset ℤ}
    (hA : IsB3 A) (hne : A.Nonempty) (hno : ¬ ∃ L, IsCopy A L ∧ B ⊆ L) :
    B.card - 3 ≤ unorderedCount A B := by
  apply gap_of_overlap_lt_card hA hne
  by_contra! h
  obtain ⟨L, hL, hsize⟩ := maxOverlap_attained A B
  have hsub : B ∩ L ⊆ B := fun _ hx => (Finset.mem_inter.mp hx).1
  have heq : B ∩ L = B := Finset.eq_of_subset_of_card_le hsub (by omega)
  apply hno
  refine ⟨L, hL, ?_⟩
  intro x hx
  have hxInter : x ∈ B ∩ L := by rwa [heq]
  exact (Finset.mem_inter.mp hxInter).2

end W872SpectralGapAllSizes
