import ExtensionFamily
import Orientation

namespace Erdos142Interval90.ContiguousReduction

open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF
open Erdos142Interval90.ExtensionClosure Erdos142Interval90.Orientation

def goodWord (m : Nat) : Bool :=
  decide (count m.testBit 0 45 = 23 ∧ mask m.testBit 0 45 = m)

theorem prefix_of_large {words : List Nat} (good : words.all goodWord = true)
    (family : Family words)
    (cover : ∀ {v : Nat → Bool}, Free v 45 → 23 ≤ count v 0 45 → ∃ m ∈ words, Contains v 45 m)
    (listed : ∀ {v : Nat → Bool}, Free v 90 → mask v 0 45 ∈ words → count v 0 90 ≤ 40)
    (first : ∀ {v : Nat → Bool}, Free v 90 → mask v 0 45 = 31804531573431 → count v 0 90 ≤ 39)
    (second : ∀ {v : Nat → Bool}, Free v 90 → mask v 0 45 = 32608170874599 → count v 0 90 ≤ 38)
    {s : Nat → Bool} (free : Free s 90) (large : 41 ≤ count s 0 90) :
    count s 0 45 ≤ 22 := by
  have f : Free s 45 := fun a d hp hi => free a d hp (by omega)
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨m,hm,inc⟩ := cover f (by omega)
  rcases family f hm inc with small | left | right
  · have ok := List.all_eq_true.mp good m hm
    obtain ⟨pop,same⟩ := of_decide_eq_true (show decide (count m.testBit 0 45 = 23 ∧ mask m.testBit 0 45 = m) = true from ok)
    have eq := equal_mask_of_contains inc (by omega)
    rw [same] at eq
    have member : mask s 0 45 ∈ words := by rw [eq]; exact hm
    have bound := listed free member
    omega
  · have bound := first free left
    omega
  · have bound := second free right
    omega

theorem count_adjacent (s : Nat → Bool) (i a b : Nat) :
    count s i (a+b) = count s i a + count s (i+a) b := by
  induction a generalizing i with
  | zero => simp [count]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [count,ih]
    rw [show i+1+a = i+(a+1) by omega]
    omega

theorem both_halves_and_upper
    (initialBound : ∀ {v : Nat → Bool}, Free v 90 → 41 ≤ count v 0 90 → count v 0 45 ≤ 22)
    {s : Nat → Bool} (free : Free s 90) :
    (41 ≤ count s 0 90 → count s 0 45 ≤ 22 ∧ count s 45 45 ≤ 22) ∧ count s 0 90 ≤ 44 := by
  have halves (large : 41 ≤ count s 0 90) : count s 0 45 ≤ 22 ∧ count s 45 45 ≤ 22 := by
    have whole := count_reflect s 90 0 90 (by decide)
    change count (reflect 90 s) 0 90 = count s 0 90 at whole
    have right := initialBound (free_reflect free) (by omega)
    have tail := count_reflect s 90 0 45 (by decide)
    change count (reflect 90 s) 0 45 = count s 45 45 at tail
    exact ⟨initialBound free large, by omega⟩
  refine ⟨halves,?_⟩
  by_cases large : 41 ≤ count s 0 90
  · obtain ⟨left,right⟩ := halves large
    have total := count_adjacent s 0 45 45
    change count s 0 90 = count s 0 45 + count s 45 45 at total
    omega
  · omega

#print axioms prefix_of_large
#print axioms both_halves_and_upper
end Erdos142Interval90.ContiguousReduction
