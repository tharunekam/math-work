import WindowBound90
namespace Erdos142Interval90.PhysicalCaps
open FourTermInterval
/-- Sharp interval bounds needed by the physical suffix proof. -/
structure SmallCaps (s : Nat → Bool) : Prop where
  width4 (a : Nat) (fits : a+4 ≤ 90) : count s a 4 ≤ 3
  width5 (a : Nat) (fits : a+5 ≤ 90) : count s a 5 ≤ 4
  width7 (a : Nat) (fits : a+7 ≤ 90) : count s a 7 ≤ 5
  width12 (a : Nat) (fits : a+12 ≤ 90) : count s a 12 ≤ 8
  width14 (a : Nat) (fits : a+14 ≤ 90) : count s a 14 ≤ 9
  width16 (a : Nat) (fits : a+16 ≤ 90) : count s a 16 ≤ 10
  width18 (a : Nat) (fits : a+18 ≤ 90) : count s a 18 ≤ 11
  width20 (a : Nat) (fits : a+20 ≤ 90) : count s a 20 ≤ 12
  width22 (a : Nat) (fits : a+22 ≤ 90) : count s a 22 ≤ 13
  width23 (a : Nat) (fits : a+23 ≤ 90) : count s a 23 ≤ 14

theorem omitSite {s : Nat → Bool} {a n b : Nat} (absent : s a = false)
    (tail : count s (a+1) n ≤ b) : count s a (n+1) ≤ b := by
  simpa only [count, absent, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using tail

theorem allowSite {s : Nat → Bool} {a n b : Nat}
    (tail : count s (a+1) n ≤ b) : count s a (n+1) ≤ b+1 := by
  rw [count]
  split <;> omega

theorem joinIntervals {s : Nat → Bool} {a n m k l : Nat}
    (one : count s a n ≤ k) (two : count s (a+n) m ≤ l) :
    count s a (n+m) ≤ k+l := by rw [count_append]; exact Nat.add_le_add one two

end Erdos142Interval90.PhysicalCaps
