import SevenRegisteredAll
import SevenNormAll
import ElevenSparseSixComplete

namespace Erdos132.CappedElevenRigidity

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.EndpointDeletions (regularImage)
open Erdos132.DirectSixNormalization (cat4 cat5 cat6 normal4_0 normalized5 normalized6)
open Erdos132.SevenNormalization (cat7 normal7)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Every eleven-point set with at most five distances and multiplicity
at most thirteen for each realized distance is a regular eleven-gon. -/
theorem regular_capped_eleven (A : Finset Plane) (size : A.card=11)
    (levels : (spectrum A).card≤5) (low : ∀d∈spectrum A,pairMultiplicity A d≤13) :
    regularImage 11 A := by
  classical
  have sum:=Erdos132.ThirteenFrequency.total A
  rw [size] at sum
  have bound : (∑d∈spectrum A,pairMultiplicity A d)≤(spectrum A).card*13 := by
    calc
      _ ≤ ∑ _d ∈ spectrum A, (13 : Nat) := sum_le_sum low
      _ = _ := by simp
  have exactFive : (spectrum A).card=5 := by omega
  have cap (d : ℝ) : pairMultiplicity A d≤13 := by
    by_cases present : d∈spectrum A
    · exact low d present
    · have empty : (A.offDiag.filter fun e=>dist e.1 e.2=d)=∅ := by
        apply filter_eq_empty_iff.mpr
        intro e he equal
        exact present (mem_image.mpr ⟨e,he,equal⟩)
      have null:=Erdos132.ThirteenFrequency.twice_frequency A d
      rw [empty,card_empty] at null
      omega
  have seven:=Erdos132.SevenPinGeometry.no_sparse_seven cat4 cat5 cat6 cat7 normal4_0
    normalized5 normalized6 normal7 Erdos132.SevenPinGeometry.registered_index A size exactFive cap
  exact Erdos132.SixPinMeasurements.regular_of_seven A size exactFive seven cap

theorem twelve_six_distances (A : Finset Plane) (size : A.card=12) (levels : (spectrum A).card=6) :
    2≤(rareDistances A).card := by
  classical
  by_contra short
  have someRare : (rareDistances A).Nonempty := by
    by_contra empty
    have common (d : ℝ) (seen : d∈spectrum A) : 13≤pairMultiplicity A d := by
      by_contra notCommon
      have rare : d∈rareDistances A := mem_filter.mpr
        ⟨seen,Erdos132.CollinearRare.realized_pos seen,by omega⟩
      exact empty ⟨d,rare⟩
    have lower : (spectrum A).card*13≤∑d∈spectrum A,pairMultiplicity A d := by
      calc
        _ = ∑ _d ∈ spectrum A,(13 : Nat) := by simp
        _ ≤ _ := sum_le_sum common
    have all:=Erdos132.ThirteenFrequency.total A
    rw [size] at all
    omega
  have count : (rareDistances A).card=1 := by have pos:=card_pos.mpr someRare;omega
  obtain ⟨d,unique⟩:=card_eq_one.mp count
  apply Erdos132.EndpointDeletions.no_unique_at_regular_boundary A 5 11 (by decide) (by omega)
    levels (by rw [size];decide) ?_ d unique
  intro v hv five cap
  apply regular_capped_eleven (A.erase v) (by rw [card_erase_of_mem hv,size]) five
  intro t ht
  simpa only [size] using cap t ht

end Erdos132.CappedElevenRigidity
#print axioms Erdos132.CappedElevenRigidity.regular_capped_eleven
#print axioms Erdos132.CappedElevenRigidity.twelve_six_distances
