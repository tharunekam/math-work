import Mathlib

namespace PentominoCounter

/-- Hole count before index i in the row-major Boolean input word. -/
def prefix (hole : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => prefix hole i + if hole i then 1 else 0

def reached (hole : ℕ → Bool) (i j : ℕ) : Prop := j + 1 ≤ prefix hole i

theorem prefix_mono (hole : ℕ → Bool) : Monotone (prefix hole) := by
  apply monotone_nat_of_le_succ
  intro i
  simp [prefix]

/-- The canonical valuation of the auxiliary counter variables satisfies
every clause emitted by the sequential bound. Index j refers to the
threshold j+1. The final clause excludes overflow. -/
theorem counter_assignment (hole : ℕ → Bool) (length bound : ℕ)
    (total : prefix hole length ≤ bound) :
    ∀ i < length,
      (hole i = true → reached hole (i + 1) 0) ∧
      (∀ j, reached hole i j → reached hole (i + 1) j) ∧
      (∀ j, reached hole i j → hole i = true → reached hole (i + 1) (j + 1)) ∧
      (∀ j, j + 1 = bound → reached hole i j → hole i = true → False) := by
  intro i hi
  have remaining := prefix_mono hole (show i + 1 ≤ length by omega)
  constructor
  · intro yes
    simp [reached, prefix, yes]
  constructor
  · intro j old
    exact old.trans (prefix_mono hole (Nat.le_succ i))
  constructor
  · intro j old yes
    simp only [reached] at old ⊢
    simp [prefix, yes] <;> omega
  · intro j last old yes
    simp only [reached] at old
    simp [prefix, yes] at remaining
    omega

end PentominoCounter

#print axioms PentominoCounter.counter_assignment
