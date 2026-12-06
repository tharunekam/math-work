import AnchorCoverCount
import StabilityAveraging
import StabilityQuadratic

/-! # Reconstruction from an almost-compatible integer difference set -/

open scoped BigOperators

namespace W872StabilityReconstruction

open W34Signed W34Difference W872StabilityGeometry W872AnchorCoverCount

def IsCopy (A : Finset ℕ) (L : Finset ℤ) : Prop :=
  ∃ t : ℤ, L = A.image (fun a => t + (a : ℤ)) ∨
    L = A.image (fun a => t - (a : ℤ))

private noncomputable def scores (A : Finset ℕ) (B : Finset ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (B.card + 1)).filter
    (fun j => ∃ L, IsCopy A L ∧ (B ∩ L).card = j)

private theorem score_mem {A : Finset ℕ} {B L : Finset ℤ} (hL : IsCopy A L) :
    (B ∩ L).card ∈ scores A B := by
  classical
  have hs : B ∩ L ⊆ B := fun _ h => (Finset.mem_inter.mp h).1
  have hc := Finset.card_le_card hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L, hL, rfl⟩

private theorem scores_nonempty (A : Finset ℕ) (B : Finset ℤ) : (scores A B).Nonempty := by
  let L := A.image (fun a => (0 : ℤ) + (a : ℤ))
  exact ⟨(B ∩ L).card, score_mem (show IsCopy A L from ⟨0, Or.inl rfl⟩)⟩

/-- The maximum is taken over all integer translations of either sign.
Every attainable cardinal belongs to the finite range 0 through |B|. -/
noncomputable def maxOverlap (A : Finset ℕ) (B : Finset ℤ) : ℕ :=
  (scores A B).max' (scores_nonempty A B)

theorem maxOverlap_attained (A : Finset ℕ) (B : Finset ℤ) :
    ∃ L, IsCopy A L ∧ (B ∩ L).card = maxOverlap A B := by
  classical
  have h : maxOverlap A B ∈ scores A B :=
    Finset.max'_mem _ (scores_nonempty A B)
  exact (Finset.mem_filter.mp h).2

theorem card_inter_le_maxOverlap {A : Finset ℕ} {B L : Finset ℤ} (hL : IsCopy A L) :
    (B ∩ L).card ≤ maxOverlap A B :=
  Finset.le_max' _ _ (score_mem hL)

theorem maxOverlap_le_card (A : Finset ℕ) (B : Finset ℤ) : maxOverlap A B ≤ B.card := by
  obtain ⟨L, _, he⟩ := maxOverlap_attained A B
  rw [← he]
  exact Finset.card_le_card (show B ∩ L ⊆ B from fun _ h => (Finset.mem_inter.mp h).1)

def bad (A : Finset ℕ) (x y : ℤ) : Prop := x - y ∉ differenceSet A

noncomputable def degreeSum (A : Finset ℕ) (B : Finset ℤ) : ℕ := by
  classical
  exact ∑ x ∈ B, (B.filter (bad A x)).card

/-- Half the sum of the missing degrees. Every missing pair of distinct
vertices contributes one unit when A is nonempty. -/
noncomputable def missingPairs (A : Finset ℕ) (B : Finset ℤ) : ℝ :=
  (degreeSum A B : ℝ) / 2

theorem best_cut_bound {A : Finset ℕ} {B : Finset ℤ} (hA : IsB3 A) :
    ((B.card : ℝ) - (maxOverlap A B : ℝ)) * ((maxOverlap A B : ℝ) - 2)
      ≤ missingPairs A B := by
  classical
  obtain ⟨L, ⟨t, ht⟩, hbest⟩ := maxOverlap_attained A B
  have hraw := translate_missing_degree_bound (B := B) hA t ht
  rw [hbest] at hraw
  change 2 * (B.card - maxOverlap A B) * (maxOverlap A B - 2) ≤ degreeSum A B at hraw
  have hkm := maxOverlap_le_card A B
  by_cases hk : 2 ≤ maxOverlap A B
  · have hr : (2 : ℝ) * ((B.card - maxOverlap A B : ℕ) : ℝ) *
        ((maxOverlap A B - 2 : ℕ) : ℝ) ≤ (degreeSum A B : ℝ) := by exact_mod_cast hraw
    rw [Nat.cast_sub hkm, Nat.cast_sub hk] at hr
    norm_num only [Nat.cast_ofNat] at hr
    unfold missingPairs
    nlinarith only [hr]
  · have hk' : (maxOverlap A B : ℝ) ≤ 2 := by
      exact_mod_cast (show maxOverlap A B ≤ 2 by omega)
    have hm' : (maxOverlap A B : ℝ) ≤ B.card := by exact_mod_cast hkm
    apply (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm') (sub_nonpos.mpr hk')).trans
    unfold missingPairs
    positivity

private theorem bad_irrefl {A : Finset ℕ} (hA : A.Nonempty) (x : ℤ) : ¬ bad A x x := by
  obtain ⟨a, ha⟩ := hA
  intro h
  exact h (mem_differenceSet.mpr ⟨a, ha, a, ha, by omega⟩)

/-- Good-edge averaging and the two anchor copies pick out the large branch
of the quadratic cut estimate in the sparse-error regime. -/
theorem best_mean_bound {A : Finset ℕ} {B : Finset ℤ} (hA : IsB3 A) (hne : A.Nonempty)
    (hm : 2 < B.card) (hsmall : missingPairs A B ≤ ((B.card : ℝ) - 2)^2 / 8) :
    (B.card : ℝ) + 2 - 4 * missingPairs A B / B.card ≤ 2 * (maxOverlap A B : ℝ) := by
  classical
  have hsym (x y : ℤ) : bad A x y ↔ bad A y x :=
    not_congr (W872AnchorCoverCount.difference_mem_swap (A := A) (x := x) (y := y))
  have hex := W872StabilityAveraging.exists_good_of_sparse (B := B) (bad A)
    (bad_irrefl hne) hm hsmall
  obtain ⟨u, hu, v, hv, huv, hgood, hdeg⟩ :=
    W872StabilityAveraging.exists_good_edge (B := B) (bad A) hsym (bad_irrefl hne) hex
  have hd : u - v ∈ differenceSet A := by simpa only [bad, not_not] using hgood
  obtain ⟨t, a, ha, b, hb, hab, hu', hv'⟩ := coordinates_of_good_pair huv hd
  subst u
  subst v
  let C := B.filter (fun z => (t + (a : ℤ)) - z ∈ differenceSet A ∧
    (t + (b : ℤ)) - z ∈ differenceSet A)
  let d₁ := (B.filter (bad A (t + a))).card
  let d₂ := (B.filter (bad A (t + b))).card
  have hcommon : B.card ≤ C.card + d₁ + d₂ := by
    simpa only [C, d₁, d₂, bad, not_not] using
      W872StabilityAveraging.common_neighbors_card B (bad A) (t + a) (t + b)
  let L := A.image (fun c => t + (c : ℤ))
  let R := A.image (fun c => t + (a : ℤ) + (b : ℤ) - (c : ℤ))
  have hcover : C.card + 2 ≤ (B ∩ L).card + (B ∩ R).card :=
    anchor_cover_count hA ha hb hab t hu hv
  have hL := card_inter_le_maxOverlap (B := B) (show IsCopy A L from ⟨t, Or.inl rfl⟩)
  have hR := card_inter_le_maxOverlap (B := B)
    (show IsCopy A R from ⟨t + a + b, Or.inr rfl⟩)
  have hn : B.card + 2 ≤ 2 * maxOverlap A B + (d₁ + d₂) := by omega
  have hr : (B.card : ℝ) + 2 ≤ 2 * (maxOverlap A B : ℝ) + ((d₁ + d₂ : ℕ) : ℝ) := by
    exact_mod_cast hn
  change B.card * (d₁ + d₂) ≤ 2 * degreeSum A B at hdeg
  have hdR : (B.card : ℝ) * ((d₁ + d₂ : ℕ) : ℝ) ≤ 2 * (degreeSum A B : ℝ) := by
    exact_mod_cast hdeg
  have hp : (0 : ℝ) < B.card := by exact_mod_cast (show 0 < B.card by omega)
  have hdiv : ((d₁ + d₂ : ℕ) : ℝ) ≤ 4 * missingPairs A B / B.card := by
    apply (le_div_iff₀ hp).2
    unfold missingPairs
    nlinarith only [hdR]
  linarith only [hr, hdiv]

/-- All quantities in this estimate are computed from the supplied sets. -/
theorem reconstruction_bound {A : Finset ℕ} {B : Finset ℤ} (hA : IsB3 A)
    (hne : A.Nonempty) (hm : 2 < B.card)
    (hsmall : missingPairs A B ≤ ((B.card : ℝ) - 2)^2 / 8) :
    (B.card : ℝ) - (maxOverlap A B : ℝ) ≤
      ((B.card : ℝ) - 2 - Real.sqrt (((B.card : ℝ) - 2)^2 - 4 * missingPairs A B)) / 2 :=
  W872StabilityQuadratic.outside_count_le (by exact_mod_cast hm) (best_cut_bound hA)
    (best_mean_bound hA hne hm hsmall) hsmall

/-- In particular, an actual translated or reflected copy leaves at most
the stated number of elements of B uncovered. -/
theorem exists_recovering_copy {A : Finset ℕ} {B : Finset ℤ} (hA : IsB3 A)
    (hne : A.Nonempty) (hm : 2 < B.card)
    (hsmall : missingPairs A B ≤ ((B.card : ℝ) - 2)^2 / 8) :
    ∃ L, IsCopy A L ∧ ((B \ L).card : ℝ) ≤
      ((B.card : ℝ) - 2 - Real.sqrt (((B.card : ℝ) - 2)^2 - 4 * missingPairs A B)) / 2 := by
  classical
  obtain ⟨L, hL, hmax⟩ := maxOverlap_attained A B
  refine ⟨L, hL, ?_⟩
  have hsub : B ∩ L ⊆ B := fun _ hx => (Finset.mem_inter.mp hx).1
  have he : B \ L = B \ (B ∩ L) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [he, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hmax]
  exact reconstruction_bound hA hne hm hsmall

/-- A set of nine or more vertices that fits no single copy has at least
|B|−3 missing unordered pairs. No Fourier hypothesis is used. -/
theorem incongruent_gap {A : Finset ℕ} {B : Finset ℤ} (hA : IsB3 A)
    (hne : A.Nonempty) (hm : 9 ≤ B.card) (hmiss : maxOverlap A B < B.card) :
    (B.card : ℝ) - 3 ≤ missingPairs A B := by
  have hstep : maxOverlap A B + 1 ≤ B.card := by omega
  have hreal : (maxOverlap A B : ℝ) + 1 ≤ B.card := by exact_mod_cast hstep
  exact W872StabilityQuadratic.missing_pair_gap (k := (maxOverlap A B : ℝ))
    (by exact_mod_cast hm) (by linarith only [hreal])
    (best_cut_bound hA) (fun hs => best_mean_bound hA hne (by omega) hs)

end W872StabilityReconstruction
