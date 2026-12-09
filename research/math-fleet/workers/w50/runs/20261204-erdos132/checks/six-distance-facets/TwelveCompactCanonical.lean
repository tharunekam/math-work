import CompactTwelveCatalog
import TwelveCompactWalk
import CappedElevenRigidity
import TwelveFiveSparseSeven

namespace Erdos132.TwelveCloud
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SevenPinGeometry (cloud_from_drawing)
open Erdos132.DirectSixNormalization (cat4 cat5 cat6 normal4_0 normalized5 normalized6)
open Erdos132.SevenNormalization (cat7 normal7)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

private theorem few_of_short {A : Finset Plane} (size : A.card=12)
    (short : (rareDistances A).card<2) : (spectrum A).card≤6 := by
  classical
  let H:=spectrum A\rareDistances A
  have sub : rareDistances A⊆spectrum A:=filter_subset _ _
  have partition:=card_sdiff_add_card_eq_card sub
  have each (d : ℝ) (hd : d∈H) : 13≤pairMultiplicity A d := by
    obtain ⟨seen,absent⟩:=mem_sdiff.mp hd
    by_contra low
    exact absent (mem_filter.mpr ⟨seen,Erdos132.CollinearRare.realized_pos seen,by omega⟩)
  have cover : H⊆spectrum A:=sdiff_subset
  have cost : H.card*13≤∑ d∈spectrum A,pairMultiplicity A d := calc
    _ = ∑ _d∈H,(13:Nat) := by simp
    _ ≤ ∑ d∈H,pairMultiplicity A d := sum_le_sum each
    _ ≤ _ := sum_le_sum_of_subset cover
  have total:=Erdos132.ThirteenFrequency.total A
  rw [size] at total
  change H.card+(rareDistances A).card=(spectrum A).card at partition
  omega


theorem at_most_five (A : Finset Plane) (size : A.card=12) (small : (spectrum A).card≤5) :
    2≤(rareDistances A).card := by
  obtain ⟨B,sub,nr,few⟩:=Erdos132.EvenDiameterTwelve.sparse_seven A size small
  obtain ⟨pal⟩:=Erdos132.SixPinMeasurements.split_exists_le_five sub small few
  obtain ⟨i,hi,⟨d⟩⟩:=Erdos132.SevenNormalization.seven_points cat4 cat5 cat6 cat7
    normal4_0 normalized5 normalized6 normal7 B nr pal.squared pal.squared_inj pal.squared_ne pal.distances
  obtain ⟨g,cert⟩:=Erdos132.SixPinExcluded.Every.member complete_catalog (List.mem_range.mpr hi)
  obtain ⟨c,same⟩:=cloud_from_drawing sub pal d g.root.width
  exact from_raw c g size (by rwa [same]) cert

theorem twelve_rare_distances (A : Finset Plane) (size : A.card=12) : 2≤(rareDistances A).card := by
  classical
  by_contra tooFew
  have bound:=few_of_short size (by omega)
  by_cases five : (spectrum A).card≤5
  · exact tooFew (at_most_five A size five)
  · exact tooFew (Erdos132.CappedElevenRigidity.twelve_six_distances A size (by omega))

end Erdos132.TwelveCloud
#print axioms Erdos132.TwelveCloud.at_most_five
#print axioms Erdos132.TwelveCloud.twelve_rare_distances
