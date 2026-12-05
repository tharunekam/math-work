import Mathlib

/-! Bounded search for completion of a finite integer Golomb ruler. -/

namespace W65.OptimalEight

/-- The list of old differences is extended once per accepted mark.
The branch interval leaves one integer per mark still required after x. -/
def completes (bound : Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, first, marks, used =>
    (List.range' first (bound + 1 - (first + rem))).any fun x =>
      (marks.all fun a => !(used.contains (x - a))) &&
        completes bound rem (x + 1) (x :: marks) (marks.map (fun a => x - a) ++ used)

set_option maxRecDepth 262144
set_option maxHeartbeats 0

/-- No eight distinct marks can be placed in [1,34] subject to the incremental
unique-positive-difference test. Soundness for arbitrary sets is proved separately. -/
theorem no_completion_34 : completes 34 8 1 [] [] = false := by decide

#print axioms no_completion_34
end W65.OptimalEight
