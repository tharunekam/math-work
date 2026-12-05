import Mathlib

/-! # Digit values and finite-alphabet Chomsky normal form grammars -/

namespace W69CNF

/-- Terminal and binary productions in Chomsky normal form. -/
structure Grammar (V : Type*) (b : ℕ) where
  start : V
  terminal : V → Fin b → Prop
  binary : V → V → V → Prop

inductive Generates {V : Type*} {b : ℕ} (G : Grammar V b) : V → List (Fin b) → Prop
  | digit {g d} (h : G.terminal g d) : Generates G g [d]
  | join {g l r u w} (h : G.binary g l r) (hl : Generates G l u)
      (hr : Generates G r w) : Generates G g (u ++ w)

/-- The numerical value of a digit string written most significant digit first. -/
def value {b : ℕ} : List (Fin b) → ℕ
  | [] => 0
  | d :: w => d.val * b ^ w.length + value w

theorem value_join {b : ℕ} (u w : List (Fin b)) :
    value (u ++ w) = value u * b ^ w.length + value w := by
  induction u with
  | nil => simp [value]
  | cons d u ih => simp [value,ih,pow_add]; ring

theorem positive_length {V : Type*} {b : ℕ} {G : Grammar V b}
    {g w} (h : Generates G g w) : 0 < w.length := by
  induction h with
  | digit => simp
  | join _ _ _ hl hr => simp only [List.length_append]; omega

/-- The values of all words of length n at the grammar's start symbol.
Fixed length makes the representation injective for every base at least two. -/
def values {V : Type*} {b : ℕ} (G : Grammar V b) (n : ℕ) : Set ℕ :=
  {z | ∃ w, Generates G G.start w ∧ w.length = n ∧ value w = z}

end W69CNF
