import MidpointClass

namespace Erdos142Interval90.MidpointEight
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.CentralFibre Erdos142Interval90.TruthColumns

theorem mask_contains {s : Nat → Bool} {core : Nat} (bound : core < 2^45)
    (contains : RightContains s core) : mask s 45 45 &&& core = core := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  cases bit : core.testBit j with
  | false => simp
  | true =>
    have inside : j < 45 := by
      by_contra h
      have power : 2^45 ≤ 2^j := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound power)
      exact Bool.noConfusion (off.symm.trans bit)
    simpa only [mask_testBit s 45 45 j inside, Bool.and_true] using contains j inside bit

theorem bilateral_of_right
    (right_bound : ∀ t : Nat → Bool, Free t 90 → 20 ≤ count t 0 45 →
      20 ≤ count t 45 45 → count t 45 12 ≤ 7)
    {s : Nat → Bool} (free : Free s 90) (left : 20 ≤ count s 0 45)
    (right : 20 ≤ count s 45 45) : count s 33 12 ≤ 7 ∧ count s 45 12 ≤ 7 := by
  refine ⟨?_, right_bound s free left right⟩
  have front : count (Orientation.reflect 90 s) 0 45 = count s 45 45 :=
    Orientation.count_reflect s 90 0 45 (by decide)
  have back : count (Orientation.reflect 90 s) 45 45 = count s 0 45 :=
    Orientation.count_reflect s 90 45 45 (by decide)
  have middle : count (Orientation.reflect 90 s) 45 12 = count s 33 12 :=
    Orientation.count_reflect s 90 45 12 (by decide)
  rw [← middle]
  exact right_bound _ (Orientation.free_reflect free) (front.symm ▸ right) (back.symm ▸ left)

#print axioms mask_contains
#print axioms bilateral_of_right
end Erdos142Interval90.MidpointEight
