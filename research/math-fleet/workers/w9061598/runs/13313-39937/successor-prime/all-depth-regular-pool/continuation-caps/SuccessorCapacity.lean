import Lean.Elab.Tactic.Omega

namespace E1052.SuccessorCapacity

variable {α : Type}

def mass (capacity : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => capacity x + mass capacity xs

theorem mass_append (capacity : α → Nat) (left right : List α) :
    mass capacity (left ++ right) = mass capacity left + mass capacity right := by
  induction left with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.add_assoc]

/-- Each transition charges one available predecessor. Its continuation may
consume at most the predecessor's potential, after paying the current cost.
Other predecessors may be discarded at any stage. -/
inductive Run (capacity : α → Nat) : List α → Nat → List α → Prop
  | stop (xs : List α) : Run capacity xs 0 xs
  | extend {left right : List α} {p q : α} {cost spent : Nat} {final : List α}
      (bounded : cost + capacity q ≤ capacity p)
      (tail : Run capacity (left ++ q :: right) spent final) :
      Run capacity (left ++ p :: right) (cost + spent) final
  | discard {left right : List α} {p : α} {spent : Nat} {final : List α}
      (tail : Run capacity (left ++ right) spent final) :
      Run capacity (left ++ p :: right) spent final

theorem cost_and_remainder {capacity : α → Nat} {roots final : List α} {spent : Nat}
    (h : Run capacity roots spent final) :
    spent + mass capacity final ≤ mass capacity roots := by
  induction h with
  | stop xs => simp
  | extend bounded tail ih =>
    simp only [mass_append, mass] at ih ⊢
    omega
  | discard tail ih =>
    simp only [mass_append, mass] at ih ⊢
    omega

theorem total_cost {capacity : α → Nat} {roots final : List α} {spent : Nat}
    (h : Run capacity roots spent final) : spent ≤ mass capacity roots := by
  have hbound := cost_and_remainder h
  omega

theorem capacity_excludes {capacity : α → Nat} {roots final : List α}
    {spent base required : Nat} (h : Run capacity roots spent final)
    (required_le : required ≤ base + spent)
    (capacity_lt : base + mass capacity roots < required) : False := by
  have hbound := total_cost h
  omega

end E1052.SuccessorCapacity
