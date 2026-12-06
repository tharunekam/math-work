import LongCapacity
import IntervalPartition

namespace Erdos142Interval90.MaskedPartition
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask
open Erdos142Interval90.Boundary Erdos142Interval90.LongCapacity Erdos142Interval90.TruthColumns

/-- The first 22 sites retain their individual availability bits. The remaining 23 are unrestricted. -/
def packed (a : Nat) := append a (2^23-1) 22

theorem supported {s : Nat → Bool} {a i : Nat} (free : Free s 90)
    (origin : allowed (mask s 0 45) = a) (inside : i < 45) (on : s (45+i) = true) :
    (packed a).testBit i = true := by
  rw [packed, append_get]
  by_cases early : i < 22
  · simpa only [possible, origin, if_pos early] using possible_at free i on
  · simp only [if_neg early, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega

theorem suffix {s : Nat → Bool} {a k : Nat} (free : Free s 90)
    (origin : allowed (mask s 0 45) = a) (certified : Local 45 (packed a) k) :
    count s 45 45 ≤ k := by
  let right := fun i => s (45+i)
  have safe : Free right 45 := free_translate free (by decide : 45+45≤90)
  have upper := certified right safe (fun _ inside on => supported free origin inside on)
  simpa only [right, count_translate, Nat.add_zero] using upper

theorem upper40 {s : Nat → Bool} {a : Nat} (free : Free s 90)
    (origin : allowed (mask s 0 45) = a) (density : count s 0 45 ≤ 21)
    (certified : Local 45 (packed a) 19) : count s 0 90 ≤ 40 := by
  have upper := suffix free origin certified
  have split : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.MaskedPartition
