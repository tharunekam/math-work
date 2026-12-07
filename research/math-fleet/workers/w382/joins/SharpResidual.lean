import Residual41

namespace Erdos142Interval90.Remaining
open FourTermInterval

/-- With the 22- and 24-point bounds proved, 42 forces exactly 21 points in each half. -/
theorem balanced_of_42 (exact22 : Exact22)
    (at24 : ∀ t : Nat → Bool, Free t 90 → count t 0 45 = 24 → count t 45 45 ≤ 16)
    {s : Nat → Bool} (free : Free s 90) (many : 42 ≤ count s 0 90) :
    count s 0 45 = 21 ∧ count s 45 45 = 21 := by
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  have left := at24 s free
  let t := Orientation.reflect 90 s
  have rf : Free t 90 := Orientation.free_reflect free
  have swapL : count t 0 45 = count s 45 45 := Orientation.count_reflect s 90 0 45 (by decide)
  have swapR : count t 45 45 = count s 0 45 := Orientation.count_reflect s 90 45 45 (by decide)
  have right := at24 t rf
  rw [swapL,swapR] at right
  have cases := populations exact22 free (by omega)
  rcases cases with lr | rl
  · exact balanced (by omega) left lr
  · exact (balanced (by omega) right rl).symm

theorem upper41_of_no_balanced (exact22 : Exact22)
    (at24 : ∀ t : Nat → Bool, Free t 90 → count t 0 45 = 24 → count t 45 45 ≤ 16)
    (no_pair : ∀ t : Nat → Bool, Free t 90 → count t 0 45 = 21 → count t 45 45 = 21 → False)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 41 := by
  by_cases large : 42 ≤ count s 0 90
  · obtain ⟨l,r⟩ := balanced_of_42 exact22 at24 free large
    exact False.elim (no_pair s free l r)
  · omega

#print axioms balanced_of_42
#print axioms upper41_of_no_balanced
end Erdos142Interval90.Remaining
