import SpanReduction

namespace Erdos142Interval90.SpanReduction
open FourTermInterval FourTermInterval.Endpoint Erdos142Interval90.Orientation

/-- The suffix capacity required when the initial half has exactly k points. -/
def SuffixBound (k b : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → count s 0 45 = k → count s 45 45 ≤ b

private theorem split90 (s : Nat → Bool) :
    count s 0 90 = count s 0 45 + count s 45 45 := by
  have split (i a b : Nat) : count s i (a+b) = count s i a + count s (i+a) b := by
    induction b with
    | zero => simp [count]
    | succ b ih =>
      rw [Nat.add_succ,count_snoc,ih,count_snoc,Nat.add_assoc i a b,Nat.add_assoc]
  exact split 0 45 45

/-- Checking the two possible populations of the denser half suffices. -/
theorem upper_of_suffix_bounds (cap : InitialCap)
    (twentyOne : SuffixBound 21 19) (twentyTwo : SuffixBound 22 18) : Upper 90 40 := by
  have oneSide (v : Nat → Bool) (free : Free v 90) (large : 41 ≤ count v 0 90)
      (dense : 21 ≤ count v 0 45) : False := by
    have limit := cap v free large
    have split := split90 v
    rcases (show count v 0 45 = 21 ∨ count v 0 45 = 22 by omega) with h | h
    · have tail := twentyOne v free h
      omega
    · have tail := twentyTwo v free h
      omega
  intro s free
  apply Nat.le_of_not_lt
  intro large
  by_cases dense : 21 ≤ count s 0 45
  · exact oneSide s free large dense
  · have total := split90 s
    have swapped := count_reflect s 90 0 45 (by decide)
    have same := count_reflect s 90 0 90 (by decide)
    change count (reflect 90 s) 0 45 = count s 45 45 at swapped
    change count (reflect 90 s) 0 90 = count s 0 90 at same
    exact oneSide (reflect 90 s) (free_reflect free) (by omega) (by omega)

#print axioms upper_of_suffix_bounds
end Erdos142Interval90.SpanReduction
