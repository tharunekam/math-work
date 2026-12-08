import DensePhysical24Complete
import DenseRightPage2880

namespace Erdos142Interval90.TightDense24

open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.DensePopulation Erdos142Interval90.DenseRightSpectrum
open Erdos142Interval90.DenseRightSpectrum.Checked

set_option maxRecDepth 65536
set_option maxHeartbeats 0

/-- These are the final two entries of the archived right-capacity table. -/
def firstRow : Entry := ⟨31804531573431, 15, 28782241259776, []⟩
def secondRow : Entry := ⟨32608170874599, 14, 32483831709696, []⟩

private theorem firstExact : Exact firstRow :=
  page2880Exact firstRow (List.mem_of_getElem? (i := 12) rfl)

private theorem secondExact : Exact secondRow :=
  page2880Exact secondRow (List.mem_of_getElem? (i := 13) rfl)

private theorem physicalWords : P24.words = [firstRow.left, secondRow.left] := by
  decide +kernel

/-- The maximum right population is 15 for the first physical left mask,
and 14 for the second. Both maxima have explicit right-mask witnesses. -/
theorem exact_fibres : Exact firstRow ∧ Exact secondRow := ⟨firstExact, secondExact⟩

/-- With 24 points on the left, at most 15 of the 45 right sites can be occupied. -/
theorem right_of_twenty_four {s : Nat → Bool} (free : Free s 90)
    (size : count s 0 45 = 24) : count s 45 45 ≤ 15 := by
  have half : Free s 45 := by
    intro a d pos within
    exact free a d pos (by omega)
  have member := RangedCatalogue.complete P24.cover s half size
  rw [physicalWords] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with first | second
  · exact firstExact.1 s free first
  · have bound : count s 45 45 ≤ 14 := secondExact.1 s free second
    omega

/-- A 24+15 board exists, so the uniform right bound cannot be decreased. -/
theorem attains_twenty_four_fifteen :
    ∃ s : Nat → Bool, Free s 90 ∧ count s 0 45 = 24 ∧ count s 45 45 = 15 := by
  obtain ⟨s, free, fixed, _, right⟩ := firstExact.2.1
  refine ⟨s, free, ?_, right⟩
  have equal : count s 0 45 = count firstRow.left.testBit 0 45 := by
    apply FourTermInterval.GroupedMask.count_agree
    intro i _ hi
    have h := mask_testBit s 0 45 i (by omega)
    simpa only [fixed,Nat.zero_add] using h.symm
  exact equal.trans (by decide +kernel)

#print axioms exact_fibres
#print axioms right_of_twenty_four
#print axioms attains_twenty_four_fifteen
end Erdos142Interval90.TightDense24
