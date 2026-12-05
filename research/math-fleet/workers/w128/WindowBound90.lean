import SpanBounds
import Verified18

namespace FourTermInterval

/-- Counting chosen positions over adjacent half-open intervals adds their counts. -/
theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]

/-- Every run of adjacent equal-width windows inherits the sum of their bounds. -/
theorem upper_of_equal_windows {width b n : Nat} {chosen : Nat → Bool}
    (localBound : ∀ {selected : Nat → Bool}, Free selected width → count selected 0 width ≤ b)
    (free : Free chosen n) (start copies : Nat) (inside : start + copies * width ≤ n) :
    count chosen start (copies * width) ≤ copies * b := by
  induction copies with
  | zero => simp [count]
  | succ copies ih =>
    rw [Nat.succ_mul] at inside
    have previous := ih (by omega)
    have last := localBound (free_translate free (start := start + copies * width)
      (width := width) (by omega))
    rw [count_translate, Nat.add_zero] at last
    rw [Nat.succ_mul, Nat.succ_mul, count_append]
    exact Nat.add_le_add previous last

/-- Three length-30 windows cover all 90 positions. -/
theorem upper90_of_block30
    (upper30 : ∀ {selected : Nat → Bool}, Free selected 30 → count selected 0 30 ≤ 18)
    {chosen : Nat → Bool} (free : Free chosen 90) : count chosen 0 90 ≤ 54 :=
  upper_of_equal_windows upper30 free 0 3 (by decide)

/-- The same bound applies to the number of set bits of an arbitrary 90-bit mask. -/
theorem upper90_mask_of_block30
    (upper30 : ∀ {selected : Nat → Bool}, Free selected 30 → count selected 0 30 ≤ 18)
    (x : BitVec 90) (free : Free x.getLsbD 90) : count x.getLsbD 0 90 ≤ 54 :=
  upper90_of_block30 upper30 free

/-- A checked negative exhaustive search for 19 points in 30 supplies the block bound. -/
theorem upper90_of_search30 (checked : search 30 0 [] 19 = false)
    {chosen : Nat → Bool} (free : Free chosen 90) : count chosen 0 90 ≤ 54 :=
  upper90_of_block30 (fun h => upper_of_search checked h) free

/-- The checked 18-position bound gives an unconditional bound for 90 positions. -/
theorem upper90_le55 {chosen : Nat → Bool} (free : Free chosen 90) : count chosen 0 90 ≤ 55 :=
  upper_of_equal_windows upper18 free 0 5 (by decide)

/-- Four windows of length 22 leave only two unconstrained positions. -/
theorem upper90_of_block22
    (upper22 : ∀ {selected : Nat → Bool}, Free selected 22 → count selected 0 22 ≤ 13)
    {chosen : Nat → Bool} (free : Free chosen 90) : count chosen 0 90 ≤ 54 := by
  have first := upper_of_equal_windows upper22 free 0 4 (by decide)
  have last := count_le chosen 88 2
  calc
    count chosen 0 90 = count chosen 0 88 + count chosen 88 2 := count_append chosen 0 88 2
    _ ≤ 54 := Nat.add_le_add first last

/-- Three windows of length 24 and one of length 18 reduce the bound to 53. -/
theorem upper90_of_block24
    (upper24 : ∀ {selected : Nat → Bool}, Free selected 24 → count selected 0 24 ≤ 14)
    {chosen : Nat → Bool} (free : Free chosen 90) : count chosen 0 90 ≤ 53 := by
  have first := upper_of_equal_windows upper24 free 0 3 (by decide)
  have last := upper_of_equal_windows upper18 free 72 1 (by decide)
  calc
    count chosen 0 90 = count chosen 0 72 + count chosen 72 18 := count_append chosen 0 72 18
    _ ≤ 53 := Nat.add_le_add first last

#print axioms upper90_le55
#print axioms upper90_of_block22
#print axioms upper90_of_block24
#print axioms upper90_of_block30
#print axioms upper90_mask_of_block30
#print axioms upper90_of_search30

end FourTermInterval
