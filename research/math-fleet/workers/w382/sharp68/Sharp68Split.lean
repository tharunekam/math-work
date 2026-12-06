import RangeTable
import PackedFree
import Orientation
import AvailabilityCatalogue

namespace Erdos142Interval90.Sharp68
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.TruthColumns Erdos142Interval90.Orientation

def padded (s : Nat → Bool) (j : Nat) := decide (j < 68) && s j

theorem padded_free {s : Nat → Bool} (free : Free s 68) : Free (padded s) 90 := by
  intro a d pos _ p0 p1 p2 p3
  simp only [padded,Bool.and_eq_true,decide_eq_true_eq] at p0 p1 p2 p3
  exact free a d pos p3.1 p0.2 p1.2 p2.2 p3.2

theorem same_count (s : Nat → Bool) (a n : Nat) (room : a+n ≤ 68) :
    count (padded s) a n = count s a n := by
  apply count_agree
  intro j _ hj
  simp [padded,show j < 68 by omega]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem no_fifteen : validMasks 23 15 = 0 := by decide +kernel

theorem last23 {s : Nat → Bool} (free : Free s 90) : count s 45 23 ≤ 14 := by
  apply Nat.le_of_not_lt
  intro tooLarge
  obtain ⟨t, size, sub⟩ := thin s 45 23 15 (by omega)
  have safe : Free t 90 := by
    intro a d pos room p0 p1 p2 p3
    exact free a d pos room (sub _ p0) (sub _ p1) (sub _ p2) (sub _ p3)
  have translated : Free (fun i => t (45+i)) 23 := free_translate safe (by decide : 45+23 ≤ 90)
  have exactSize : count (fun i => t (45+i)) 0 23 = 15 := by
    simpa only [count_translate,Nat.add_zero] using size
  have hit := valid_member translated exactSize
  rw [no_fifteen] at hit
  simp at hit

/-- The large 45-site end is reflected when it lies on the left. Once it
has at most 22 points, only the three densest sizes of the other end can
exceed a total of 33. -/
theorem combine
    (largeEnd : ∀ {s : Nat → Bool}, Free s 90 → 23 ≤ count s 23 45 → count s 0 68 ≤ 33)
    (at12 : ∀ {s : Nat → Bool}, Free s 90 → count s 45 23 = 12 → count s 0 45 < 22)
    (at13 : ∀ {s : Nat → Bool}, Free s 90 → count s 45 23 = 13 → count s 0 45 < 21)
    (at14 : ∀ {s : Nat → Bool}, Free s 90 → count s 45 23 = 14 → count s 0 45 < 19)
    {s : Nat → Bool} (free : Free s 68) : count s 0 68 ≤ 33 := by
  let t := padded s
  have legal : Free t 90 := padded_free free
  have total : count t 0 68 = count s 0 68 := same_count s 0 68 (by decide)
  by_cases dense : 23 ≤ count t 0 45
  · let v := reflect 68 s
    have vr : Free v 68 := free_reflect free
    have rev : count v 23 45 = count s 0 45 := count_reflect s 68 23 45 (by decide)
    have reverseTotal : count v 0 68 = count s 0 68 := count_reflect s 68 0 68 (by decide)
    have original := same_count s 0 45 (by decide)
    change 23 ≤ count (padded s) 0 45 at dense
    have tail := same_count v 23 45 (by decide)
    have cap := largeEnd (padded_free vr) (by omega : 23 ≤ count (padded v) 23 45)
    have same := same_count v 0 68 (by decide)
    omega
  · have both : count t 0 68 = count t 0 45 + count t 45 23 := count_append t 0 45 23
    have cap := last23 legal
    by_cases low : count t 45 23 ≤ 11
    · omega
    · have packed : count t 45 23 = 12 ∨ count t 45 23 = 13 ∨ count t 45 23 = 14 := by omega
      rcases packed with h | h | h
      · have := at12 legal h
        omega
      · have := at13 legal h
        omega
      · have := at14 legal h
        omega

theorem attained : ∃ s : Nat → Bool, Free s 68 ∧ count s 0 68 = 33 :=
  ⟨Nat.testBit 273375817683956515687, PackedFree.sound 68 273375817683956515687 (by decide +kernel),
    by decide +kernel⟩

end Erdos142Interval90.Sharp68
