import SharpResidual
import Erdos142Upper42
import DensePhysical24Complete

namespace Erdos142Interval90

open FourTermInterval

theorem opposite_of_exact24 (s : Nat → Bool) (free : Free s 90) (size : count s 0 45 = 24) :
    count s 45 45 ≤ 16 := by
  have h := DensePopulation.P24.upper free size
  have sum : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

theorem balanced_at_42 {s : Nat → Bool} (free : Free s 90) (size : 42 ≤ count s 0 90) :
    count s 0 45 = 21 ∧ count s 45 45 = 21 :=
  Remaining.balanced_of_42 DenseHalves.Global42.exact_twenty_two opposite_of_exact24 free size

/-- Exactly two unordered population pairs can attain 41 points. -/
theorem pairs_at_41 {s : Nat → Bool} (free : Free s 90) (size : count s 0 90 = 41) :
    let a := count s 0 45
    let b := count s 45 45
    ((a = 21 ∧ b = 20) ∨ (a = 23 ∧ b = 18)) ∨ ((b = 21 ∧ a = 20) ∨ (b = 23 ∧ a = 18)) := by
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  have identify {a b : Nat} (sum : a+b=41) (large : a=24 → b≤16)
      (which : Remaining.RemainingPairs a b) : (a=21 ∧ b=20) ∨ (a=23 ∧ b=18) := by
    rcases which with h | h | h | h | h
    · exact Or.inl h
    · omega
    · exact Or.inr h
    · have := large h.1
      omega
    · omega
  have cases := Remaining.populations DenseHalves.Global42.exact_twenty_two free (by omega)
  rcases cases with f | r
  · exact Or.inl (identify (by omega) (opposite_of_exact24 s free) f)
  · let t := Orientation.reflect 90 s
    have left : count t 0 45 = count s 45 45 := Orientation.count_reflect s 90 0 45 (by decide)
    have right : count t 45 45 = count s 0 45 := Orientation.count_reflect s 90 45 45 (by decide)
    have bound := opposite_of_exact24 t (Orientation.free_reflect free)
    rw [left,right] at bound
    exact Or.inr (identify (by omega) bound r)

#print axioms opposite_of_exact24
#print axioms balanced_at_42
#print axioms pairs_at_41
end Erdos142Interval90
