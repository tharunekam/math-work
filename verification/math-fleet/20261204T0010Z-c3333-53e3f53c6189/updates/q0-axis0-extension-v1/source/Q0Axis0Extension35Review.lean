import CrossFold35Review
import Q0Axis0Soundness35Review

/-!
Constructive extension of a boundary assignment for the saved q0_axis0 block.
The imported formula contains rows 62339 through 62967 of the saved base CNF.
The gate order, signed occurrences, clause rows and terminal units are imported
from the same soundness module. This source requires both imports to elaborate.
-/

open Std.Sat
open Packing35.SignedGateAssemblyReview
open Packing35.CrossExtensionReview
open Packing35.CrossFoldReview
open Packing35.Q0Axis0SoundnessReview

namespace Packing35.Q0Axis0ExtensionReview

/-- Every input is available when its gate runs. The 92 outputs receive
    consecutive fresh IDs from 9409 through 9500. -/
theorem axis_allocation_certificate :
    axisGates.length = 46 ∧ freshSequence 9408 axisGates = true := by
  decide +kernel

def axisExtend (assign : ℕ → Bool) : ℕ → Bool :=
  extendGates 9408 axisGates assign

theorem axis_extend_invariant (assign : ℕ → Bool) :
    (∀ idx, idx ≤ 9408 → axisExtend assign idx = assign idx) ∧
      (assemble axisGates).eval (axisExtend assign) = true := by
  have preserved := extendGates_invariant axisGates 9408 assign
    axis_allocation_certificate.2
  exact ⟨preserved.1, (assemble_eval_iff (axisExtend assign) axisGates).mpr preserved.2⟩

/-- Both polarities and every repeated occurrence use the same old assignment. -/
theorem axis_extend_input (assign : ℕ → Bool) :
    q0Axis0InputSum (axisExtend assign) = q0Axis0InputSum assign := by
  have same := (axis_extend_invariant assign).1
  have old_bit (idx : ℕ) (polarity : Bool) (small : idx ≤ 9408) :
      signedBit (axisExtend assign) (idx, polarity) = signedBit assign (idx, polarity) := by
    change CounterGatesReview.bit (axisExtend assign idx == polarity) =
      CounterGatesReview.bit (assign idx == polarity)
    rw [same idx small]
  simp (disch := omega) only [q0Axis0InputSum, old_bit]

theorem axis_units_of_value_twenty_five (assign : ℕ → Bool)
    (value : axisOutputValue assign = 25) : axisUnits.eval assign = true := by
  have decode (b0 b1 b2 b3 b4 b5 : Bool) :
      CounterGatesReview.bit b0 + 2 * CounterGatesReview.bit b1 +
        4 * CounterGatesReview.bit b2 + 8 * CounterGatesReview.bit b3 +
        16 * CounterGatesReview.bit b4 + 32 * CounterGatesReview.bit b5 = 25 →
        b0 = true ∧ b1 = false ∧ b2 = false ∧ b3 = true ∧ b4 = true ∧ b5 = false := by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
  apply (axis_units_iff assign).mpr
  apply decode (assign 9455) (assign 9479) (assign 9491) (assign 9497) (assign 9499) (assign 9500)
  simpa only [axisOutputValue, signedBit, positive_literal] using value

/-- From the signed input sum alone, compute an assignment for all 629 rows
    that agrees with the given assignment on every ID up to 9408. -/
theorem axis_auxiliary_extension (assign : ℕ → Bool)
    (total : q0Axis0InputSum assign = 25) :
    (∀ idx, idx ≤ 9408 → axisExtend assign idx = assign idx) ∧
      q0Axis0Formula.eval (axisExtend assign) = true := by
  have facts := axis_extend_invariant assign
  have conservation := axis_gates_conservation (axisExtend assign) facts.2
  have output : axisOutputValue (axisExtend assign) = 25 :=
    conservation.symm.trans ((axis_extend_input assign).trans total)
  refine ⟨facts.1, ?_⟩
  rw [axis_formula_eq, CNF.eval_append, Bool.and_eq_true]
  exact ⟨facts.2, axis_units_of_value_twenty_five (axisExtend assign) output⟩

#print axioms axis_allocation_certificate
#print axioms axis_extend_invariant
#print axioms axis_extend_input
#print axioms axis_units_of_value_twenty_five
#print axioms axis_auxiliary_extension

end Packing35.Q0Axis0ExtensionReview
