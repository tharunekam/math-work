import BoundarySites
import CappedSearch
import WindowBound90

namespace Erdos142Interval90.Boundary
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped

/-- Only the first 22 points of the second half can be excluded by three points
from the first half. Beyond them all points remain available in this estimate. -/
def possible (left i : Nat) : Bool := if i < 22 then (allowed left).testBit i else true

theorem possible_at {s : Nat → Bool} (free : Free s 90) (i : Nat) (on : s (45+i) = true) :
    possible (mask s 0 45) i = true := by
  by_cases early : i < 22
  · simpa only [possible, if_pos early] using allowed_at free early on
  · simp [possible, early]

theorem count_of_supported {s t : Nat → Bool} (start width : Nat)
    (subset : ∀ i, s i = true → t i = true) : count s start width ≤ count t start width := by
  induction width generalizing start with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have tail := ih (start+1)
    cases h : s start with
    | false => cases h₂ : t start <;> simp [count,h,h₂] <;> omega
    | true => simpa only [count,h,subset start h,if_true,Nat.add_le_add_iff_left] using tail

/-- On each part, use the smaller of its geometric capacity and its total
number of accessible sites. All parts are consecutive and disjoint. -/
def budget (cap : Nat → Nat) (available : Nat → Bool) (start : Nat) : List Nat → Nat
  | [] => 0
  | width :: tail => min (cap width) (count available start width) +
      budget cap available (start+width) tail

theorem partition_upper {s available : Nat → Bool} {n : Nat} {cs : List Nat}
    (known : CapsValid cs) (free : Free s n) (subset : ∀ i, s i = true → available i = true)
    (parts : List Nat) (start : Nat) (inside : start+parts.sum ≤ n) :
    count s start parts.sum ≤ budget (bound cs) available start parts := by
  induction parts generalizing start with
  | nil => exact Nat.le_refl 0
  | cons w tail ih =>
    have fit : start+w+tail.sum ≤ n := by simpa only [List.sum_cons, Nat.add_assoc] using inside
    have first := bound_sound known free start w (by omega)
    have second := count_of_supported start w subset
    have localBound : count s start w ≤ min (bound cs w) (count available start w) := by
      by_cases cheaper : bound cs w ≤ count available start w
      · simpa only [Nat.min_eq_left cheaper] using first
      · simpa only [Nat.min_eq_right (by omega : count available start w ≤ bound cs w)] using second
    have remaining := ih (start+w) fit
    simpa only [List.sum_cons,count_append,budget] using Nat.add_le_add localBound remaining

theorem partition_total {s : Nat → Bool} {cs : List Nat} (known : CapsValid cs) (free : Free s 90)
    (parts : List Nat) (covers : parts.sum = 45) :
    count s 0 90 ≤ count s 0 45 + budget (bound cs) (possible (mask s 0 45)) 0 parts := by
  let right := fun i => s (45+i)
  have inside : 0+parts.sum ≤ 45 := by omega
  have suffix := partition_upper (s := right) (n := 45) known (free_translate free (by decide : 45+45≤90))
    (possible_at free) parts 0 inside
  rw [covers] at suffix
  have same : count right 0 45 = count s 45 45 := by
    simp only [right,count_translate,Nat.add_zero]
  rw [same] at suffix
  have both : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  rw [both]
  exact Nat.add_le_add_left suffix _

end Erdos142Interval90.Boundary
