import MixedPlan
import RowMixedFront

namespace Erdos142Interval90.MixedFront
open FourTermInterval FourTermInterval.PositivePhysical FourTermInterval.PositiveRules
open FourTermInterval.GroupedMask (Oracle cost)
open Erdos142Interval90.PhysicalMaskedDecision (availableWord)
open Erdos142Interval90.WholeRight (Safe)

def partitionTest (cap : Nat → Nat) (left footprint : Nat) : Bool :=
  let w := availableWord (left ||| (footprint <<< 45)) 0
  decide (cost cap w 45 [22,23] ≤ 19) || decide (cost cap w 45 [23,22] ≤ 19)

theorem partitionTest_sound {cap : Nat → Nat} {left p : Nat}
    (tested : partitionTest cap left p = true) : mixedBound cap left p ≤ 19 := by
  rcases Bool.or_eq_true.mp tested with first | second
  · exact Nat.le_trans (Nat.min_le_left _ _) (of_decide_eq_true first)
  · exact Nat.le_trans (Nat.min_le_right _ _) (of_decide_eq_true second)

def shortRowExcluded (cap : Nat → Nat) (left : Nat) : Bool :=
  let table := physicalTable left
  Positive22.allPermitted (guard (fun j => table[j]?.getD [])) take (partitionTest cap left) 0

theorem short_row_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {left : Nat}
    (closed : shortRowExcluded cap left = true)
    (coverage : ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p) : Safe left := by
  intro s free held
  by_contra! many
  obtain ⟨p,found⟩ := coverage s free (by omega)
  have trial := all_permitted free held physicalRows (fun j => (physicalTable left)[j]?.getD [])
    (physicalTable_correct left) (partitionTest cap left) closed found.1 found.2
  have capBounds := partitionTest_sound trial
  have physical := mixed_bound_sound free oracle held found
  omega

end Erdos142Interval90.MixedFront

namespace FourTermInterval.LeftZdd
open Erdos142Interval90.MixedFront (shortRowExcluded short_row_sound)

theorem short_plan_sound {cap : Nat → Nat} (oracle : GroupedMask.Oracle 23 cap)
    (tree : Plan) (fuel id base : Nat)
    (verified : checkWith (shortRowExcluded cap) tree fuel id base = true) :
    PhysicalClaim fuel id base :=
  plan_sound_with (test := shortRowExcluded cap)
    (fun _ cut coverage => short_row_sound oracle cut coverage) tree fuel id base verified

#print axioms short_plan_sound
end FourTermInterval.LeftZdd
