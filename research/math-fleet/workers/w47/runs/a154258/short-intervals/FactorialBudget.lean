module
prelude
public import Init.Data.List.Basic
public import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.ShortIntervals

def positive : Nat → Nat
  | 0 => 0
  | _+1 => 1

def multiple : Nat → Nat
  | 0 => 0
  | 1 => 0
  | _+2 => 1

def occupied : List Nat → Nat
  | [] => 0
  | n::ns => positive n + occupied ns

def repeated : List Nat → Nat
  | [] => 0
  | n::ns => multiple n + repeated ns

def incidences : List Nat → Nat
  | [] => 0
  | n::ns => n + incidences ns

def orderedPairs : List Nat → Nat
  | [] => 0
  | n::ns => n*(n-1) + orderedPairs ns

/-- First- and second-factorial-moment bounds with no analytic assumptions. -/
theorem factorial_budget (ns : List Nat) :
    occupied ns ≤ incidences ns ∧
    2 * incidences ns ≤ 2 * occupied ns + orderedPairs ns ∧
    2 * repeated ns ≤ orderedPairs ns := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih
    simp only [occupied, incidences, repeated, orderedPairs]
    cases n with
    | zero => simpa [positive,multiple] using And.intro h₀ (And.intro h₁ h₂)
    | succ n =>
      cases n with
      | zero => simp [positive,multiple] <;> omega
      | succ k =>
        have hb : 2*(k+1) ≤ (k+2)*(k+1) := Nat.mul_le_mul_right _ (by omega)
        simp only [positive, multiple]
        have heq : (k+1+1)*(k+1+1-1) = (k+2)*(k+1) := rfl
        omega

end A154258.ShortIntervals
#print axioms A154258.ShortIntervals.factorial_budget
