import Case10Upper
import Case10Witness

namespace Fleet687.Component.Case10
open Fleet687.Component

/-- The exact attainable diameter for walks with adjacent differences at most ten
that omit a residue modulo every odd integer greater than one. -/
theorem sharpDiameter :
    (∀ {x : Nat} {xs : List Nat}, Walk 10 x xs → AvoidsOdd (x :: xs) →
       ∀ n ∈ x :: xs, n-x ≤ 4423) ∧
    (∃ xs : List Nat, Walk 10 0 xs ∧ 4423 ∈ 0 :: xs ∧ AvoidsOdd (0 :: xs)) := by
  refine ⟨?_, constructiveWitness⟩
  intro x xs walk avoids
  refine upper walk ?_
  intro p member
  have checked : primes.all (fun k => decide (1 < k ∧ k % 2 = 1)) = true := by decide +kernel
  have good := of_decide_eq_true (List.all_eq_true.mp checked p member)
  exact avoids p good.1 good.2

#print axioms sharpDiameter
end Fleet687.Component.Case10
