import H1Test
import H1Rank13FourSites

namespace OMA.Erdos142P21.SuffixThirteen
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.PhysicalDecision Erdos142Interval90.TruthColumns
open Erdos142Interval90.WholeRight21

/-- Every bit represented by the physical 23-site suffix selects an actual site. -/
theorem suffix_known (s : Nat → Bool) : Known s ((mask s 22 23) <<< 22) := by
  intro i hi
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨ge, bit⟩ := hi
  by_cases inside : i-22 < 23
  · rw [mask_testBit s 22 23 (i-22) inside] at bit
    exact ⟨by omega, by simpa only [show 22+(i-22)=i by omega] using bit⟩
  · have bound := mask_bounded s 22 23
    have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
      (Nat.pow_le_pow_right Nat.zero_lt_two (show 23 ≤ i-22 by omega)))
    exact False.elim (Bool.noConfusion (bit.symm.trans zero))

/-- A uniform certificate interface for the 1,185 ordinary suffixes and four
single-site refinements of the exceptional one. -/
theorem upper_of_refinements
    (ordinary : ∀ w, (validMasks 23 13).testBit w = true → w ≠ exception →
      rightOK (w <<< 22) = true)
    (refinements : ∀ i ∈ ([1, 3, 4, 5] : List Nat),
      rightOK ((exception <<< 22) ||| 2^i) = true)
    {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 21)
    (size : count s 22 23 = 13) : count s 45 45 ≤ 19 := by
  let w := mask s 22 23
  have held : Known s (w <<< 22) := suffix_known s
  by_cases exceptional : w = exception
  · have known : Known s (exception <<< 22) := by simpa only [exceptional] using held
    have split := count_append s 0 22 23
    change count s 0 45 = count s 0 22 + count s 22 23 at split
    have useOne (i : Nat) (mem : i ∈ ([1, 3, 4, 5] : List Nat)) (room : i < 90)
        (hit : s i = true) : count s 45 45 ≤ 19 :=
      Erdos142Interval90.ImplicitNineteen.good_sound Erdos142Interval90.ShortCapacity.upper
        free (known_insert known room hit) (refinements i mem)
    rcases four_sites free (by omega) known with h | h | h | h
    · exact useOne 1 (by decide) (by decide) h
    · exact useOne 3 (by decide) (by decide) h
    · exact useOne 4 (by decide) (by decide) h
    · exact useOne 5 (by decide) (by decide) h
  · let t := fun j => s (22+j)
    have legal : Free t 23 := free_translate free (by decide : 22+23 ≤ 90)
    have card : count t 0 23 = 13 := by
      rw [show count t 0 23 = count s (22+0) 23 from count_translate s 22 0 23]
      exact size
    have hit := valid_member legal card
    have same : mask t 0 23 = w := by
      simp only [w, t, Erdos142Interval90.TwoBlockCensus.shift_mask, Nat.add_zero]
    rw [same] at hit
    exact Erdos142Interval90.ImplicitNineteen.good_sound Erdos142Interval90.ShortCapacity.upper
      free held (ordinary w hit exceptional)

#print axioms upper_of_refinements
end OMA.Erdos142P21.SuffixThirteen
