import SignedGateAssembly35Review

/-!
UNCOMPILED preparation for constructive counter extension. These generic
helpers update the two next fresh natural-number IDs. Inputs may repeat and
may have either polarity. Only the input-variable bounds are required.

This file does not import WeightedNetwork35Review or assume its current hosted
run has passed. It does not yet construct the full 66-gate cross network.
-/

open Std.Sat
open Packing35.SignedGateAssemblyReview

namespace Packing35.CrossExtensionReview

theorem positive_literal (assign : ℕ → Bool) (variable : ℕ) :
    literalValue assign (variable, true) = assign variable := by
  change (assign variable == true) = assign variable
  cases (assign variable) <;> rfl

/-- Write only the next two allocator IDs, with sum first and carry second. -/
def writeFresh (assign : ℕ → Bool) (bound : ℕ) (sumBit carryBit : Bool)
    (variable : ℕ) : Bool :=
  if variable = bound + 1 then sumBit
  else if variable = bound + 2 then carryBit
  else assign variable

theorem writeFresh_sum (assign : ℕ → Bool) (bound : ℕ) (sumBit carryBit : Bool) :
    writeFresh assign bound sumBit carryBit (bound + 1) = sumBit := by
  simp [writeFresh]

theorem writeFresh_carry (assign : ℕ → Bool) (bound : ℕ) (sumBit carryBit : Bool) :
    writeFresh assign bound sumBit carryBit (bound + 2) = carryBit := by
  have different : bound + 2 ≠ bound + 1 := by omega
  simp [writeFresh, different]

theorem writeFresh_old (assign : ℕ → Bool) (bound : ℕ) (sumBit carryBit : Bool)
    (variable : ℕ) (small : variable ≤ bound) :
    writeFresh assign bound sumBit carryBit variable = assign variable := by
  have not_sum : variable ≠ bound + 1 := by omega
  have not_carry : variable ≠ bound + 2 := by omega
  simp [writeFresh, not_sum, not_carry]

theorem writeFresh_literal (assign : ℕ → Bool) (bound : ℕ) (sumBit carryBit : Bool)
    (lit : Signed ℕ) (small : lit.1 ≤ bound) :
    literalValue (writeFresh assign bound sumBit carryBit) lit =
      literalValue assign lit := by
  unfold literalValue
  rw [writeFresh_old assign bound sumBit carryBit lit.1 small]

/-- Any earlier formula using only already allocated IDs retains its truth value. -/
theorem writeFresh_formula (assign : ℕ → Bool) (bound : ℕ) (sumBit carryBit : Bool)
    (formula : CNF ℕ) (bounded : ∀ variable, CNF.VarMem variable formula → variable ≤ bound) :
    formula.eval (writeFresh assign bound sumBit carryBit) = formula.eval assign := by
  exact CNF.eval_congr (writeFresh assign bound sumBit carryBit) assign formula
    (fun variable member => writeFresh_old assign bound sumBit carryBit variable
      (bounded variable member))

def freshHalf (assign : ℕ → Bool) (bound : ℕ) (a b : Signed ℕ) : ℕ → Bool :=
  writeFresh assign bound
    (Bool.xor (literalValue assign a) (literalValue assign b))
    (literalValue assign a && literalValue assign b)

def freshFull (assign : ℕ → Bool) (bound : ℕ) (a b c : Signed ℕ) : ℕ → Bool :=
  writeFresh assign bound
    (Bool.xor (Bool.xor (literalValue assign a) (literalValue assign b))
      (literalValue assign c))
    ((literalValue assign a && literalValue assign b) ||
      (literalValue assign a && literalValue assign c) ||
      (literalValue assign b && literalValue assign c))

theorem half_fresh_extension (assign : ℕ → Bool) (bound : ℕ) (a b : Signed ℕ)
    (a_small : a.1 ≤ bound) (b_small : b.1 ≤ bound) :
    (halfInstance a b (bound + 1, true) (bound + 2, true)).eval
      (freshHalf assign bound a b) = true ∧
      ∀ variable, variable ≤ bound → freshHalf assign bound a b variable = assign variable := by
  have preserved : ∀ variable, variable ≤ bound →
      freshHalf assign bound a b variable = assign variable := by
    intro variable small
    exact writeFresh_old assign bound _ _ variable small
  have old_a : literalValue (freshHalf assign bound a b) a = literalValue assign a := by
    unfold literalValue
    rw [preserved a.1 a_small]
  have old_b : literalValue (freshHalf assign bound a b) b = literalValue assign b := by
    unfold literalValue
    rw [preserved b.1 b_small]
  refine ⟨?_, preserved⟩
  apply (halfInstance_iff (freshHalf assign bound a b) a b
    (bound + 1, true) (bound + 2, true)).mpr
  constructor
  · rw [positive_literal, old_a, old_b]
    exact writeFresh_sum assign bound _ _
  · rw [positive_literal, old_a, old_b]
    exact writeFresh_carry assign bound _ _

theorem full_fresh_extension (assign : ℕ → Bool) (bound : ℕ) (a b c : Signed ℕ)
    (a_small : a.1 ≤ bound) (b_small : b.1 ≤ bound) (c_small : c.1 ≤ bound) :
    (fullInstance a b c (bound + 1, true) (bound + 2, true)).eval
      (freshFull assign bound a b c) = true ∧
      ∀ variable, variable ≤ bound → freshFull assign bound a b c variable = assign variable := by
  have preserved : ∀ variable, variable ≤ bound →
      freshFull assign bound a b c variable = assign variable := by
    intro variable small
    exact writeFresh_old assign bound _ _ variable small
  have old_a : literalValue (freshFull assign bound a b c) a = literalValue assign a := by
    unfold literalValue
    rw [preserved a.1 a_small]
  have old_b : literalValue (freshFull assign bound a b c) b = literalValue assign b := by
    unfold literalValue
    rw [preserved b.1 b_small]
  have old_c : literalValue (freshFull assign bound a b c) c = literalValue assign c := by
    unfold literalValue
    rw [preserved c.1 c_small]
  refine ⟨?_, preserved⟩
  apply (fullInstance_iff (freshFull assign bound a b c) a b c
    (bound + 1, true) (bound + 2, true)).mpr
  constructor
  · rw [positive_literal, old_a, old_b, old_c]
    exact writeFresh_sum assign bound _ _
  · rw [positive_literal, old_a, old_b, old_c]
    exact writeFresh_carry assign bound _ _

/-- The seven output bits representing 3 are uniquely determined. -/
theorem seven_bits_three_iff (b0 b1 b2 b3 b4 b5 b6 : Bool) :
    CounterGatesReview.bit b0 + 2 * CounterGatesReview.bit b1 +
      4 * CounterGatesReview.bit b2 + 8 * CounterGatesReview.bit b3 +
      16 * CounterGatesReview.bit b4 + 32 * CounterGatesReview.bit b5 +
      64 * CounterGatesReview.bit b6 = 3 ↔
      b0 = true ∧ b1 = true ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
      b5 = false ∧ b6 = false := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> decide

#print axioms positive_literal
#print axioms writeFresh_sum
#print axioms writeFresh_carry
#print axioms writeFresh_old
#print axioms writeFresh_literal
#print axioms writeFresh_formula
#print axioms half_fresh_extension
#print axioms full_fresh_extension
#print axioms seven_bits_three_iff

end Packing35.CrossExtensionReview
