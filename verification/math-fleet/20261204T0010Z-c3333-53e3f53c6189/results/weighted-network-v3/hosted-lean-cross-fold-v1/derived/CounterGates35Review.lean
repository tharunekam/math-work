import Encoding35

/-!
Exact half-adder and full-adder clause schemas from the pinned CounterCNF.
The finite checks below are ordinary kernel `decide`, never `native_decide`.

This file proves only the primitive gate schemas and their arithmetic value.
Their use in a particular signed/duplicated-literal network, the weighted
reduction loop, auxiliary numbering, exact-sum units and geometric balances
remain separate obligations. This source has not been compiled by Lean.
-/

open Std.Sat

namespace Packing35.CounterGatesReview

def bit (value : Bool) : ℕ := if value then 1 else 0

def halfFormula : CNF (Fin 4) :=
  ⟨#[
    [(0, true), (1, true), (2, false)],
    [(0, false), (1, false), (2, false)],
    [(0, true), (1, false), (2, true)],
    [(0, false), (1, true), (2, true)],
    [(0, false), (1, false), (3, true)],
    [(0, true), (3, false)],
    [(1, true), (3, false)]
  ]⟩

def fullFormula : CNF (Fin 5) :=
  ⟨#[
    [(0, true), (1, true), (2, true), (3, false)],
    [(0, true), (1, true), (2, false), (3, true)],
    [(0, true), (1, false), (2, true), (3, true)],
    [(0, true), (1, false), (2, false), (3, false)],
    [(0, false), (1, true), (2, true), (3, true)],
    [(0, false), (1, true), (2, false), (3, false)],
    [(0, false), (1, false), (2, true), (3, false)],
    [(0, false), (1, false), (2, false), (3, true)],
    [(0, false), (1, false), (4, true)],
    [(0, false), (2, false), (4, true)],
    [(1, false), (2, false), (4, true)],
    [(0, true), (1, true), (4, false)],
    [(0, true), (2, true), (4, false)],
    [(1, true), (2, true), (4, false)]
  ]⟩

/-- The seven actual half-adder clauses characterize sum and carry. -/
theorem half_formula_iff (a b s carry : Bool) :
    halfFormula.eval ![a, b, s, carry] = true ↔
      s = Bool.xor a b ∧ carry = (a && b) := by
  simp only [halfFormula, CNF.eval, ← Array.all_toList, CNF.Clause.eval]
  cases a <;> cases b <;> cases s <;> cases carry <;> decide

/-- The fourteen actual full-adder clauses characterize parity and majority. -/
theorem full_formula_iff (a b c s carry : Bool) :
    fullFormula.eval ![a, b, c, s, carry] = true ↔
      s = Bool.xor (Bool.xor a b) c ∧
      carry = ((a && b) || (a && c) || (b && c)) := by
  simp only [fullFormula, CNF.eval, ← Array.all_toList, CNF.Clause.eval]
  cases a <;> cases b <;> cases c <;> cases s <;> cases carry <;> decide

theorem half_addition (a b s carry : Bool)
    (satisfied : halfFormula.eval ![a, b, s, carry] = true) :
    bit a + bit b = bit s + 2 * bit carry := by
  rcases (half_formula_iff a b s carry).mp satisfied with ⟨hs, hc⟩
  rw [hs, hc]
  cases a <;> cases b <;> decide

theorem full_addition (a b c s carry : Bool)
    (satisfied : fullFormula.eval ![a, b, c, s, carry] = true) :
    bit a + bit b + bit c = bit s + 2 * bit carry := by
  rcases (full_formula_iff a b c s carry).mp satisfied with ⟨hs, hc⟩
  rw [hs, hc]
  cases a <;> cases b <;> cases c <;> decide

/-- Every two input bits have a satisfying, arithmetically correct extension. -/
theorem half_extension (a b : Bool) :
    ∃ s carry : Bool, halfFormula.eval ![a, b, s, carry] = true ∧
      bit a + bit b = bit s + 2 * bit carry := by
  have sat := (half_formula_iff a b (Bool.xor a b) (a && b)).mpr ⟨rfl, rfl⟩
  exact ⟨Bool.xor a b, a && b, sat, half_addition a b _ _ sat⟩

/-- Every three input bits have a satisfying, arithmetically correct extension. -/
theorem full_extension (a b c : Bool) :
    ∃ s carry : Bool, fullFormula.eval ![a, b, c, s, carry] = true ∧
      bit a + bit b + bit c = bit s + 2 * bit carry := by
  let sum := Bool.xor (Bool.xor a b) c
  let carry := (a && b) || (a && c) || (b && c)
  have sat := (full_formula_iff a b c sum carry).mpr ⟨rfl, rfl⟩
  exact ⟨sum, carry, sat, full_addition a b c _ _ sat⟩

#print axioms half_formula_iff
#print axioms full_formula_iff
#print axioms half_addition
#print axioms full_addition
#print axioms half_extension
#print axioms full_extension

end Packing35.CounterGatesReview
