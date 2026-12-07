module
prelude
public import Init.Data.List.Count
public import Init.Data.List.Nat.Sum
public import Init.Omega
@[expose] public section

namespace Erdos41.FourLeeLayers

/-- Four low absolute-value layers control the total norm of an integer word. -/
theorem layers (xs : List Nat) :
    4 * xs.length ≤ xs.sum + 4 * xs.count 0 + 3 * xs.count 1 +
      2 * xs.count 2 + xs.count 3 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases x with
    | zero =>
      simp <;> omega
    | succ x =>
      cases x with
      | zero =>
        simp <;> omega
      | succ x =>
        cases x with
        | zero =>
          simp <;> omega
        | succ x =>
          cases x with
          | zero =>
            simp <;> omega
          | succ x =>
            simp [List.count_cons] <;> omega

/-- A word with at most k sites in each signed level cannot have small balanced mass. -/
theorem obstruction (xs : List Nat) (p k s : Nat)
    (length_eq : xs.length = p) (mass_eq : xs.sum = 2*s)
    (zero_cap : xs.count 0 ≤ k) (one_cap : xs.count 1 ≤ 2*k)
    (two_cap : xs.count 2 ≤ 2*k) (three_cap : xs.count 3 ≤ 2*k)
    (codimension : 8*k ≤ p+1) : p ≤ s+1 := by
  have h := layers xs
  omega

end Erdos41.FourLeeLayers

#print axioms Erdos41.FourLeeLayers.layers
#print axioms Erdos41.FourLeeLayers.obstruction
