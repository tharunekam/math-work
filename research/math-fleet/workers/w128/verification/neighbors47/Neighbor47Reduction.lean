import WindowBound90

namespace FourTermInterval.NeighborPacking

/-- A stronger right-side certificate for the 121 extrema and left-side
certificates for all 8,081 selections of size at least 17 would give 47. -/
theorem global47
    (cap26 : ∀ {s}, Free s 26 → count s 0 26 ≤ 15)
    (cap32 : ∀ {s}, Free s 32 → count s 0 32 ≤ 18)
    (leftDense : ∀ {s}, Free s 58 → 17 ≤ count s 0 32 → count s 0 58 ≤ 30)
    (rightFull : ∀ {s}, Free s 58 → 18 ≤ count s 26 32 → count s 0 58 ≤ 29)
    (middleFull : ∀ {s}, Free s 58 → 15 ≤ count s 0 26 → count s 0 58 ≤ 31)
    {s : Nat → Bool} (h : Free s 90) : count s 0 90 ≤ 47 := by
  have first := upper_of_equal_windows cap32 h 0 1 (by decide)
  have middle := upper_of_equal_windows cap26 h 32 1 (by decide)
  have final := upper_of_equal_windows cap32 h 58 1 (by decide)
  change count s 0 32 ≤ 18 at first
  change count s 32 26 ≤ 15 at middle
  change count s 58 32 ≤ 18 at final
  have along : count s 0 90 = count s 0 32 + count s 32 58 := count_append s 0 32 58
  have across : count s 0 90 = count s 0 58 + count s 58 32 := count_append s 0 58 32
  have head : count s 0 58 = count s 0 32 + count s 32 26 := count_append s 0 32 26
  have f58 : Free s 58 := by
    intro a d hd hi
    exact h a d hd (by omega)
  have tail := free_translate h (start := 32) (width := 58) (by decide)
  by_cases fullRight : 18 ≤ count s 58 32
  · have hr : 18 ≤ count (fun j => s (32+j)) 26 32 := by
      simpa only [count_translate] using fullRight
    have hk := rightFull tail hr
    rw [count_translate] at hk
    change count s 32 58 ≤ 29 at hk
    omega
  by_cases denseLeft : 17 ≤ count s 0 32
  · have hk := leftDense f58 denseLeft
    omega
  by_cases fullMiddle : 15 ≤ count s 32 26
  · have hm : 15 ≤ count (fun j => s (32+j)) 0 26 := by
      simpa only [count_translate, Nat.add_zero] using fullMiddle
    have hk := middleFull tail hm
    rw [count_translate] at hk
    change count s 32 58 ≤ 31 at hk
    omega
  omega

#print axioms global47
end FourTermInterval.NeighborPacking
