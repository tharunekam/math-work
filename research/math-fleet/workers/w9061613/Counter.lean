import Std

namespace PentominoCounter

/-- Hole count before index i in the row-major Boolean input word. -/
def holeTally (hole : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => holeTally hole i + if hole i then 1 else 0

def reached (hole : Nat → Bool) (i j : Nat) : Prop := j + 1 ≤ holeTally hole i

theorem prefix_mono (hole : Nat → Bool) {i j : Nat} (hij : i ≤ j) :
    holeTally hole i ≤ holeTally hole j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (by simp [holeTally])

/-- The canonical valuation of the auxiliary counter variables satisfies
every clause emitted by the sequential bound. Index j refers to the
threshold j+1. The final clause excludes overflow. -/
theorem counter_assignment (hole : Nat → Bool) (length bound : Nat)
    (total : holeTally hole length ≤ bound) :
    ∀ i < length,
      (hole i = true → reached hole (i + 1) 0) ∧
      (∀ j, reached hole i j → reached hole (i + 1) j) ∧
      (∀ j, reached hole i j → hole i = true → reached hole (i + 1) (j + 1)) ∧
      (∀ j, j + 1 = bound → reached hole i j → hole i = true → False) := by
  intro i hi
  have remaining := prefix_mono hole (show i + 1 ≤ length by omega)
  constructor
  · intro yes
    simp [reached, holeTally, yes]
  constructor
  · intro j old
    exact Nat.le_trans old (prefix_mono hole (Nat.le_succ i))
  constructor
  · intro j old yes
    simp only [reached] at old ⊢
    simp [holeTally, yes] <;> omega
  · intro j last old yes
    simp only [reached] at old
    simp [holeTally, yes] at remaining
    omega

end PentominoCounter

#print axioms PentominoCounter.counter_assignment
