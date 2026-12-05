module
prelude
public import Init.Omega
public import Init.Data.List.Basic

@[expose] public section
namespace FibonacciCover.SparseCurveCounts

/-- The number of unordered pairs of distinct choices among n possibilities. -/
def pairs : Nat → Nat
  | 0 => 0
  | n + 1 => pairs n + n

def represented : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

def multiple : Nat → Nat
  | 0 => 0
  | 1 => 0
  | _ + 2 => 1

def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | n :: rest => f n + total f rest

private theorem mass_point (n : Nat) : n ≤ represented n + pairs n := by
  cases n with
  | zero => decide
  | succ n => simp only [represented, pairs]; omega

private theorem double_point (n : Nat) : multiple n ≤ pairs n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n => simp only [multiple, pairs]; omega

private theorem support_point (n : Nat) : represented n ≤ n := by
  cases n with
  | zero => decide
  | succ n => simp only [represented]; omega

/-- For arbitrary finite multiplicities, the number of represented inputs is
    between the first moment minus its collision budget and the first moment. -/
theorem finite_bonferroni (counts : List Nat) :
    total represented counts ≤ total id counts ∧
    total id counts ≤ total represented counts + total pairs counts := by
  induction counts with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons n rest ih =>
    have hp := mass_point n
    have hs := support_point n
    simp only [total, id_eq]
    cases ih with
    | intro h₁ h₂ => constructor <;> omega

/-- Every input with at least two different shifts spends at least one
    unordered pair in the same global collision budget. -/
theorem multiply_represented_le_collisions (counts : List Nat) :
    total multiple counts ≤ total pairs counts := by
  induction counts with
  | nil => exact Nat.le_refl _
  | cons n rest ih =>
    have hp := double_point n
    simp only [total]
    omega

#print axioms finite_bonferroni
#print axioms multiply_represented_le_collisions
end FibonacciCover.SparseCurveCounts
