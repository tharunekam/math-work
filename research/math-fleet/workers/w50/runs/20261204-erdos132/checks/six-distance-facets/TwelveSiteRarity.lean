import TwelveFiveClassification
import CappedElevenRigidity

namespace Erdos132.TwelveSiteRarity
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- The unrestricted twelve-site finite-cardinality instance in the original
Euclidean plane, with the exact enumerated unordered-pair frequency. -/
theorem twelve_sites (A : Finset Plane) (size : A.card=12) : 2≤(rareDistances A).card := by
  classical
  by_cases few : (spectrum A).card≤5
  · exact (by decide : 2≤3).trans (Erdos132.TwelveFiveClassification.three_rare A size few)
  by_cases six : (spectrum A).card=6
  · exact Erdos132.CappedElevenRigidity.twelve_six_distances A size six
  by_contra scarce
  let T:=spectrum A\rareDistances A
  have smaller : rareDistances A⊆spectrum A:=fun _ h=>(mem_filter.mp h).1
  have count : T.card=(spectrum A).card-(rareDistances A).card:=card_sdiff_of_subset smaller
  have many : 6≤T.card := by omega
  have frequent (d : ℝ) (h : d∈T) : 13≤pairMultiplicity A d := by
    obtain ⟨seen,notRare⟩:=mem_sdiff.mp h
    by_contra short
    apply notRare
    exact mem_filter.mpr ⟨seen,Erdos132.CollinearRare.realized_pos seen,by omega⟩
  have lower : T.card*13≤∑d∈spectrum A,pairMultiplicity A d := by
    calc
      T.card*13=∑ _d∈T,(13:Nat) := by simp
      _≤∑d∈T,pairMultiplicity A d := sum_le_sum frequent
      _≤_ := sum_le_sum_of_subset_of_nonneg (sdiff_subset (spectrum A) (rareDistances A))
        (fun _ _ _=>Nat.zero_le _)
  have exactCount:=Erdos132.ThirteenFrequency.total A
  rw [size] at exactCount
  omega

end Erdos132.TwelveSiteRarity
#print axioms Erdos132.TwelveSiteRarity.twelve_sites
