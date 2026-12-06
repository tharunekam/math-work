import NineTenComplete
import OddRareMass

namespace Erdos132.ElevenDeletion

open Finset Erdos132.PlanarGram Erdos132.NineTenReduction
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical BigOperators

/-- An eleven-site counterexample must have exactly five lengths. The diameter
occurs on two to seven unordered pairs, survives deletion of every site, and
each deletion promotes at least one of the four short popular lengths to rarity. -/
theorem necessary (A : Finset Plane) (size : A.card = 11) (few : (rareDistances A).card ≤ 1) :
    ∃ D ∈ spectrum A, (∀ d ∈ spectrum A, d ≤ D) ∧ (spectrum A).card = 5 ∧
      rareDistances A = {D} ∧ 2 ≤ pairMultiplicity A D ∧ pairMultiplicity A D ≤ 7 ∧
      ∀ v ∈ A, spectrum (A.erase v) = spectrum A ∧
        ∃ d ∈ rareDistances (A.erase v), d < D ∧ 12 ≤ pairMultiplicity A d ∧
          pairMultiplicity (A.erase v) d ≤ 10 := by
  classical
  obtain ⟨B, sub, ten⟩ := exists_subset_card_eq (show 10 ≤ A.card by omega)
  have lower := (NineTenComplete.nine_and_ten.2 B ten).1.trans (card_le_card (spectrum_mono sub))
  have upper := FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card < (rareDistances A).card + A.card/2 at upper
  have five : (spectrum A).card = 5 := by omega
  have nonempty : (spectrum A).Nonempty := card_pos.mp (by omega)
  let D := (spectrum A).max' nonempty
  have hD : D ∈ spectrum A := max'_mem _ _
  have biggest (d : ℝ) (hd : d ∈ spectrum A) : d ≤ D := le_max' _ _ hd
  obtain ⟨⟨o,u⟩, pair, edge⟩ := mem_image.mp hD
  obtain ⟨ho,hu,ou⟩ := mem_offDiag.mp pair
  change dist o u = D at edge
  have positive : 0 < D := edge ▸ dist_pos.mpr ou
  have diameter (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) : dist x y ≤ D := by
    by_cases eq : x = y
    · simpa only [eq,dist_self] using positive.le
    · exact biggest _ (mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,eq⟩, rfl⟩)
  have rare : D ∈ rareDistances A := mem_filter.mpr ⟨hD,CollinearRare.realized_pos hD,
    Nat.div_le_of_le_mul (DiameterArc.diameter_edges A D positive diameter)⟩
  have only : rareDistances A = {D} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr rare) (by simpa using few)).symm
  have survive (v : Plane) (hv : v ∈ A) : spectrum (A.erase v) = spectrum A := by
    have n : (A.erase v).card = 10 := by rw [card_erase_of_mem hv, size]
    exact eq_of_subset_of_card_le (spectrum_mono (erase_subset v A))
      (five.le.trans (NineTenComplete.nine_and_ten.2 _ n).1)
  have multiple : 2 ≤ pairMultiplicity A D := by
    by_contra! low
    have pos := CollinearRare.realized_pos hD
    have single : pairMultiplicity A D = 1 := by omega
    have after : D ∈ spectrum (A.erase o) := by rw [survive o ho]; exact hD
    obtain ⟨⟨x,y⟩,p,hd⟩ := mem_image.mp after
    obtain ⟨hx,hy,xy⟩ := mem_offDiag.mp p
    have result := DiameterSeparation.unique_pair A single o u ho hu ou edge x y
      (mem_erase.mp hx).2 (mem_erase.mp hy).2 xy hd
    rcases result with left | right
    · exact (mem_erase.mp hx).1 left.1
    · exact (mem_erase.mp hy).1 right.2
  have budget := FrequencyBudget.weighted_rare_budget A
  change 2*(A.card+1)*(spectrum A \ rareDistances A).card +
    2*(∑ d ∈ rareDistances A, pairMultiplicity A d) ≤ A.card*(A.card-1) at budget
  have isSub : rareDistances A ⊆ spectrum A := filter_subset _ _
  have part := card_sdiff_add_card_eq_card isSub
  rw [only,card_singleton,five] at part
  have four : (spectrum A \ {D}).card = 4 := by omega
  rw [size,only,four,sum_singleton] at budget
  refine ⟨D,hD,biggest,five,only,multiple,by omega,?_⟩
  intro v hv
  have n : (A.erase v).card = 10 := by rw [card_erase_of_mem hv, size]
  refine ⟨survive v hv,?_⟩
  have two := (NineTenComplete.nine_and_ten.2 (A.erase v) n).2
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < (rareDistances (A.erase v)).card)
  obtain ⟨d,hd,diff⟩ : ∃ d ∈ rareDistances (A.erase v), d ≠ D := by
    by_cases same : x = D
    · exact ⟨y,hy,fun eq => ne (same.trans eq.symm)⟩
    · exact ⟨x,hx,same⟩
  obtain ⟨realized,_,localCap⟩ := mem_filter.mp hd
  have full : d ∈ spectrum A := spectrum_mono (erase_subset v A) realized
  have global : 12 ≤ pairMultiplicity A d := by
    by_contra! small
    have both : d ∈ rareDistances A := mem_filter.mpr
      ⟨full,CollinearRare.realized_pos full,by omega⟩
    rw [only,mem_singleton] at both
    exact diff both
  exact ⟨d,hd,lt_of_le_of_ne (biggest d full) diff,global,by omega⟩

end Erdos132.ElevenDeletion
#print axioms Erdos132.ElevenDeletion.necessary
