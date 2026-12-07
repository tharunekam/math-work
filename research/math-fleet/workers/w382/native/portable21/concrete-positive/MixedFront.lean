import PositivePhysical
import WholeRight

namespace Erdos142Interval90.MixedFront
open FourTermInterval
open FourTermInterval.GroupedMask (Oracle cost partition_upper)
open FourTermInterval.PositivePhysical (Reaches allowed take all_physical_members known_positive)
open Erdos142Interval90.PhysicalDecision (Known)
open Erdos142Interval90.PhysicalMaskedDecision (availableWord available_on)
open Erdos142Interval90.WholeRight (Safe Bank)

def mixedBound (cap : Nat → Nat) (left footprint : Nat) : Nat :=
  let word := availableWord (left ||| (footprint <<< 45)) 0
  min (cost cap word 45 [22,23]) (cost cap word 45 [23,22])

private theorem halves_bound {s : Nat → Bool} {held : Nat} (free : Free s 90) (known : Known s held)
    {cap : Nat → Nat} (oracle : Oracle 23 cap) (parts : List Nat) (covers : parts.sum = 45)
    (small : ∀ p ∈ parts, p ≤ 23) :
    count s 45 45 ≤ cost cap (availableWord held 0) 45 parts := by
  have upper := partition_upper (word := availableWord held 0) oracle free parts 45 small (by omega)
    (fun i _ hi selected => available_on free known (by simp) (by omega) selected)
  simpa only [covers] using upper

theorem mixed_bound_sound {s : Nat → Bool} (free : Free s 90) {cap : Nat → Nat}
    (oracle : Oracle 23 cap) {left p : Nat} (known : Known s left) (reaches : Reaches s p) :
    count s 45 45 ≤ mixedBound cap left p := by
  have selected := known_positive reaches.1 reaches.2
  have held : Known s (left ||| (p <<< 45)) := by
    intro j bit
    rw [Nat.testBit_or,Bool.or_eq_true] at bit
    exact bit.elim (known j) (selected j)
  apply Nat.le_min.mpr
  constructor
  · exact halves_bound free held oracle [22,23] (by decide) (by simp)
  · exact halves_bound free held oracle [23,22] (by decide) (by simp)

def excluded (cap : Nat → Nat) (left : Nat) : Bool :=
  Positive22.allPermitted allowed take (fun p => decide (mixedBound cap left p ≤ 19)) left

theorem excluded_sound {cap : Nat → Nat} (oracle : Oracle 23 cap) {left : Nat}
    (closed : excluded cap left = true) {s : Nat → Bool} (free : Free s 90) (held : Known s left)
    (coverage : 20 ≤ count s 45 45 → ∃ p, Reaches s p) : count s 45 45 ≤ 19 := by
  by_contra! above
  obtain ⟨p,found⟩ := coverage (by omega)
  have tested := all_physical_members free left held (fun p => decide (mixedBound cap left p ≤ 19))
    closed found.1 found.2
  have hi := mixed_bound_sound free oracle held found
  have low := of_decide_eq_true tested
  omega

/-- Assemble the survivor bank, the guarded two-cut computation, and the physical footprint theorem. -/
theorem bank_or_cuts {cap : Nat → Nat} (oracle : Oracle 23 cap) {survivors : List Nat}
    (bank : Bank survivors) {left : Nat}
    (route : left ∈ survivors ∨ excluded cap left = true)
    (coverage : ∀ s, Free s 90 → 20 ≤ count s 45 45 → ∃ p, Reaches s p) : Safe left := by
  rcases route with present | cuts
  · exact bank left present
  · intro s free held
    exact excluded_sound oracle cuts free held (coverage s free)

#print axioms bank_or_cuts
end Erdos142Interval90.MixedFront
