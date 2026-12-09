import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13Shift165

theorem split (P : ℤ) :
    452 * (504 * P^2 + 1)^2 + 52 - 165 =
      339 * (336 * P^2 + 1) * (1008 * P^2 + 1) := by ring

-- Finite residue obligations, independent of primality assumptions.
theorem no_113_in_A : ∀ x : Fin 113, (336 * (x : ℕ)^2 + 1) % 113 ≠ 0 := by decide
theorem no_5_in_B : ∀ x : Fin 5, (1008 * (x : ℕ)^2 + 1) % 5 ≠ 0 := by decide
theorem no_cube_A_5 : ∀ x : Fin 7, (5 * (x : ℕ)^3) % 7 ≠ 1 := by decide
theorem no_cube_A_55 : ∀ x : Fin 9, (55 * (x : ℕ)^3) % 9 ≠ 4 := by decide
theorem no_cube_B_11 : ∀ x : Fin 9, (11 * (x : ℕ)^3) % 9 ≠ 1 := by decide

theorem no_two_extra_groups {T u v : ℕ} (hT : 16 ≤ T)
    (hu : 4 ≤ u) (hv : 4 ≤ v) : 167 < T*u*v := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul hT hu) hv
  omega

theorem residual_budget {T u v : ℕ}
    (hT : 16 ≤ T) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h : T*u*v ≤ 167) : u*v ≤ 10 := by
  by_contra! hn
  have hh := Nat.mul_le_mul hT hn
  nlinarith

-- Arithmetic classifier once the factorization argument excludes divisor counts 3 and 5.
theorem two_group_classifier {T u v : ℕ}
    (hT : 16 ≤ T) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hu3 : u ≠ 3) (hv3 : v ≠ 3) (hu5 : u ≠ 5) (hv5 : v ≠ 5)
    (h : T*u*v ≤ 167) :
    (u = 2 ∧ v = 2) ∨ (T ≤ 20 ∧ ((u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 4))) := by
  have hh := residual_budget hT hu hv h
  have hu' : u ≤ 5 := by
    by_contra! hn
    have h' := Nat.mul_le_mul hn hv
    nlinarith
  have hv' : v ≤ 5 := by
    by_contra! hn
    have h' := Nat.mul_le_mul hu hn
    nlinarith
  interval_cases u <;> interval_cases v <;> simp_all <;> omega

-- The exact 13 rows are computed by finite decidable enumeration after the size reduction.
-- A separate ordinary proof establishes a,b>=1 and c>=0, then these small bounds.
def rows : List (ℕ × ℕ × ℕ) :=
  [(1,1,0),(1,1,1),(1,1,2),(1,1,3),(1,2,0),(1,2,1),(1,3,0),
   (1,4,0),(2,1,0),(2,1,1),(2,2,0),(3,1,0),(4,1,0)]

theorem row_check : ∀ a b : Fin 5, ∀ c : Fin 4,
    (1 ≤ (a : ℕ) ∧ 1 ≤ (b : ℕ) ∧ 8*((a : ℕ)+1)*((b : ℕ)+1)*((c : ℕ)+2) ≤ 167) ↔
      ((a : ℕ),(b : ℕ),(c : ℕ)) ∈ rows := by decide

#print axioms split
#print axioms no_113_in_A
#print axioms no_5_in_B
#print axioms no_cube_A_5
#print axioms no_cube_A_55
#print axioms no_cube_B_11
#print axioms two_group_classifier
#print axioms row_check
end W13Shift165
