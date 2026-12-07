import TerminalFar

namespace Erdos142Interval90.RightFootprint
open FourTermInterval Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.TerminalFar (check sound)

def CoreBound (core need : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → Known s (core <<< 45) → count s 67 23 < need

theorem core_of_check {core need : Nat} (positive : 0 < need) (tree : Certificate)
    (ok : check (need-1) (core <<< 45) 0 tree = true) : CoreBound core need := by
  intro s free held
  have h := sound free tree (need-1) (core <<< 45) 0 held (by simp) ok
  omega

theorem excluded_of_enough {core need : Nat} {s : Nat → Bool}
    (free : Free s 90) (enough : need ≤ count s 67 23)
    (checked : CoreBound core need) : ¬Known s (core <<< 45) := by
  intro held
  exact (Nat.not_lt_of_ge enough) (checked s free held)

#print axioms core_of_check
end Erdos142Interval90.RightFootprint
