import FourHundredRows
import MixedFront

namespace Erdos142Interval90.MixedFront
open FourTermInterval FourTermInterval.PositivePhysical FourTermInterval.PositiveRules
open FourTermInterval.GroupedMask (Oracle)
open Erdos142Interval90.PhysicalDecision (Known)
open Erdos142Interval90.WholeRight (Safe)

def rowExcluded (cap : Nat → Nat) (left : Nat) : Bool :=
  let table := physicalTable left
  Positive22.allPermitted (guard (fun j => table[j]?.getD [])) take
    (fun p => decide (mixedBound cap left p ≤ 19)) 0

theorem row_excluded_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {left : Nat}
    (closed : rowExcluded cap left = true)
    (coverage : ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p) : Safe left := by
  intro s free held
  by_contra! above
  obtain ⟨p,found⟩ := coverage s free (by omega)
  have test := all_permitted free held physicalRows (fun j => (physicalTable left)[j]?.getD [])
    (physicalTable_correct left) (fun p => decide (mixedBound cap left p ≤ 19)) closed found.1 found.2
  have upper := mixed_bound_sound free oracle held found
  have cut := of_decide_eq_true test
  omega

#print axioms row_excluded_sound
end Erdos142Interval90.MixedFront
