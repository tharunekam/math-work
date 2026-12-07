import CoreFar
import HighNearCore

namespace Erdos142Interval90.RightFootprint
open FourTermInterval FourTermInterval.Extrema
open FourTermInterval.HighNear (Contains Rule progression_avoided not_contains twenty_needs_six)
open FourTermInterval.NearHypergraph (Avoids)
open Erdos142Interval90.PhysicalDecision (Known)

def HasFootprint (s : Nat → Bool) (family : Nat → Prop) : Prop :=
  ∃ p, family p ∧ Contains (fun j => s (45+j)) p

theorem known_of_contains {s : Nat → Bool} {core : Nat} (small : core < 2^22)
    (held : Contains (fun j => s (45+j)) core) : Known s (core <<< 45) := by
  intro i bit
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at bit
  obtain ⟨lo, present⟩ := bit
  have inside : i-45 < 22 := by
    by_contra! above
    have empty := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
      (Nat.pow_le_pow_right Nat.zero_lt_two above))
    exact Bool.noConfusion (present.symm.trans empty)
  have same : 45+(i-45) = i := by omega
  exact ⟨by omega, by simpa only [same] using held (i-45) inside present⟩

def Classified (family : Nat → Prop) (need edge : Nat) : Prop :=
  (∃ a d, 0 < d ∧ a+3*d < 22 ∧ (Rule.ap a d).mask = edge) ∨
  family edge ∨ (edge < 2^22 ∧ CoreBound edge need)

/-- The three classes include the actual progressions, the positive near masks,
and conditional upper bounds on the physical 23-site tail. -/
theorem route_weight_claim {s : Nat → Bool} {family : Nat → Prop} {need k : Nat}
    (free : Free s 90) (positive : 0 < k) (near : k ≤ count s 45 22)
    (far : need ≤ count s 67 23) (edge : Nat → Nat)
    (classes : ∀ i, Classified family need (edge i))
    (cert : NearHypergraph.Claim edge (k-1) 0 0) : HasFootprint s family := by
  by_contra no
  let sideNear := fun j => s (45+j)
  have freeNear : Free sideNear 22 := free_translate free (by decide : 45+22 ≤ 90)
  have excluded (i : Nat) : Avoids sideNear (edge i) := by
    rcases classes i with ⟨a,d,pos,room,equal⟩ | member | ⟨small,bound⟩
    · rw [←equal]
      exact progression_avoided freeNear a d pos room
    · exact not_contains (fun h => no ⟨edge i,member,h⟩)
    · apply not_contains
      intro h
      exact (excluded_of_enough free far bound) (known_of_contains small h)
  have cap := cert sideNear excluded (by simp) (by simp)
  have shift : count sideNear 0 22 = count s 45 22 := by
    simpa only [sideNear, Nat.add_zero] using count_translate s 45 0 22
  omega

theorem route_weight {s : Nat → Bool} {family : Nat → Prop} {need k : Nat}
    (free : Free s 90) (positive : 0 < k) (near : k ≤ count s 45 22)
    (far : need ≤ count s 67 23) (edge : Nat → Nat)
    (classes : ∀ i, Classified family need (edge i)) (tree : NearHypergraph.Tree)
    (cert : NearHypergraph.check edge (k-1) 0 0 tree = true) : HasFootprint s family :=
  route_weight_claim free positive near far edge classes
    (NearHypergraph.checked_claim edge tree (k-1) 0 0 cert)

/-- Combine the four middle-weight certificates with the high-near route.
The 23-site bound already excludes weights below six. -/
theorem all_right_weights {s : Nat → Bool} {family : Nat → Prop}
    (free : Free s 90) (large : 20 ≤ count s 45 45)
    (middle : ∀ k, 6 ≤ k → k ≤ 9 → count s 45 22 = k →
      20-k ≤ count s 67 23 → HasFootprint s family)
    (high : 10 ≤ count s 45 22 → HasFootprint s family) : HasFootprint s family := by
  let right := fun j => s (45+j)
  have freeRight : Free right 45 := free_translate free (by decide : 45+45 ≤ 90)
  have shift (n : Nat) : count right 0 n = count s 45 n := by
    simpa only [right, Nat.add_zero] using count_translate s 45 0 n
  have enough : 20 ≤ count right 0 45 := by rw [shift]; exact large
  have atLeast := twenty_needs_six freeRight enough
  rw [shift] at atLeast
  by_cases hi : 10 ≤ count s 45 22
  · exact high hi
  · apply middle (count s 45 22) atLeast (by omega) rfl
    have total := FourTermInterval.OuterTwenty.split_count s 45 22 23
    change count s 45 45 = count s 45 22 + count s 67 23 at total
    omega

#print axioms route_weight
#print axioms all_right_weights
end Erdos142Interval90.RightFootprint
