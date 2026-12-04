import CrossExtension35Review
import WeightedNetwork35Review

/-!
UNCOMPILED preparation for the concrete 66-gate cross-network extension.
The gate list and exact CNF block are imported, never reconstructed here.
The finite allocation certificate checks input IDs and both fresh output IDs
at every step. Repeated inputs and either input polarity remain permitted.

The imported extension and weighted modules must both pass actual Lean checks
before this draft can establish any result. In particular, the failed weighted
V1 run is not acceptance evidence for the repaired weighted V2 source.
-/

open Std.Sat
open Packing35.SignedGateAssemblyReview
open Packing35.CrossExtensionReview
open Packing35.WeightedNetworkReview

namespace Packing35.CrossFoldReview

/-- A gate's complete signed-literal support lies below the current bound. -/
def gateIdsBelow (bound : ℕ) : Gate ℕ → Prop
  | .half a b sum carry =>
      a.1 ≤ bound ∧ b.1 ≤ bound ∧ sum.1 ≤ bound ∧ carry.1 ≤ bound
  | .full a b c sum carry =>
      a.1 ≤ bound ∧ b.1 ≤ bound ∧ c.1 ≤ bound ∧
        sum.1 ≤ bound ∧ carry.1 ≤ bound

/-- Inputs are already assigned; the next two IDs are positive sum and carry. -/
def freshGate (bound : ℕ) : Gate ℕ → Bool
  | .half a b sum carry =>
      decide (a.1 ≤ bound ∧ b.1 ≤ bound ∧
        sum = (bound + 1, true) ∧ carry = (bound + 2, true))
  | .full a b c sum carry =>
      decide (a.1 ≤ bound ∧ b.1 ≤ bound ∧ c.1 ≤ bound ∧
        sum = (bound + 1, true) ∧ carry = (bound + 2, true))

def freshSequence (bound : ℕ) : List (Gate ℕ) → Bool
  | [] => true
  | gate :: rest => freshGate bound gate && freshSequence (bound + 2) rest

/-- Deterministic local output computation, retaining signed input semantics. -/
def extendGate (bound : ℕ) (gate : Gate ℕ) (assign : ℕ → Bool) : ℕ → Bool :=
  match gate with
  | .half a b _ _ => freshHalf assign bound a b
  | .full a b c _ _ => freshFull assign bound a b c

/-- Execute the imported order, allocating two new IDs at each step. -/
def extendGates (bound : ℕ) (gates : List (Gate ℕ)) (assign : ℕ → Bool) : ℕ → Bool :=
  match gates with
  | [] => assign
  | gate :: rest => extendGates (bound + 2) rest (extendGate bound gate assign)

theorem fresh_gate_support (bound : ℕ) (gate : Gate ℕ)
    (ready : freshGate bound gate = true) : gateIdsBelow (bound + 2) gate := by
  cases gate with
  | half a b sum carry =>
      have shape : a.1 ≤ bound ∧ b.1 ≤ bound ∧
          sum = (bound + 1, true) ∧ carry = (bound + 2, true) :=
        of_decide_eq_true ready
      rcases shape with ⟨ha, hb, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega⟩
  | full a b c sum carry =>
      have shape : a.1 ≤ bound ∧ b.1 ≤ bound ∧ c.1 ≤ bound ∧
          sum = (bound + 1, true) ∧ carry = (bound + 2, true) :=
        of_decide_eq_true ready
      rcases shape with ⟨ha, hb, hc, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem extendGate_sound (assign : ℕ → Bool) (bound : ℕ) (gate : Gate ℕ)
    (ready : freshGate bound gate = true) :
    gate.formula.eval (extendGate bound gate assign) = true ∧
      ∀ idx, idx ≤ bound → extendGate bound gate assign idx = assign idx := by
  cases gate with
  | half a b sum carry =>
      have shape : a.1 ≤ bound ∧ b.1 ≤ bound ∧
          sum = (bound + 1, true) ∧ carry = (bound + 2, true) :=
        of_decide_eq_true ready
      rcases shape with ⟨ha, hb, rfl, rfl⟩
      exact half_fresh_extension assign bound a b ha hb
  | full a b c sum carry =>
      have shape : a.1 ≤ bound ∧ b.1 ≤ bound ∧ c.1 ≤ bound ∧
          sum = (bound + 1, true) ∧ carry = (bound + 2, true) :=
        of_decide_eq_true ready
      rcases shape with ⟨ha, hb, hc, rfl, rfl⟩
      exact full_fresh_extension assign bound a b c ha hb hc

/-- Agreement on every gate literal preserves all of its saved clauses. -/
theorem gate_truth_preserved (bound : ℕ) (gate : Gate ℕ)
    (before after : ℕ → Bool) (support : gateIdsBelow bound gate)
    (agreement : ∀ idx, idx ≤ bound → after idx = before idx)
    (satisfied : gate.formula.eval before = true) :
    gate.formula.eval after = true := by
  have same (lit : Signed ℕ) (small : lit.1 ≤ bound) :
      literalValue after lit = literalValue before lit := by
    unfold literalValue
    rw [agreement lit.1 small]
  cases gate with
  | half a b sum carry =>
      rcases support with ⟨ha, hb, hs, hc⟩
      apply (halfInstance_iff after a b sum carry).mpr
      have relation := (halfInstance_iff before a b sum carry).mp satisfied
      simpa only [same a ha, same b hb, same sum hs, same carry hc] using relation
  | full a b c sum carry =>
      rcases support with ⟨ha, hb, hc, hs, ht⟩
      apply (fullInstance_iff after a b c sum carry).mpr
      have relation := (fullInstance_iff before a b c sum carry).mp satisfied
      simpa only [same a ha, same b hb, same c hc, same sum hs, same carry ht]
        using relation

/-- Every execution prefix retains its original IDs and satisfies every gate. -/
theorem extendGates_invariant (gates : List (Gate ℕ)) :
    ∀ (bound : ℕ) (assign : ℕ → Bool), freshSequence bound gates = true →
      (∀ idx, idx ≤ bound → extendGates bound gates assign idx = assign idx) ∧
        ∀ gate ∈ gates, gate.formula.eval (extendGates bound gates assign) = true := by
  induction gates with
  | nil =>
      intro bound assign ready
      constructor
      · intro idx small
        rfl
      · intro gate member
        cases member
  | cons gate rest ih =>
      intro bound assign ready
      have parts : freshGate bound gate = true ∧
          freshSequence (bound + 2) rest = true := by
        simpa only [freshSequence, Bool.and_eq_true] using ready
      have one := extendGate_sound assign bound gate parts.1
      have tail := ih (bound + 2) (extendGate bound gate assign) parts.2
      constructor
      · intro idx small
        change extendGates (bound + 2) rest (extendGate bound gate assign) idx = assign idx
        exact (tail.1 idx (by omega)).trans (one.2 idx small)
      · intro other member
        rcases List.mem_cons.mp member with same | member
        · subst other
          exact gate_truth_preserved (bound + 2) gate (extendGate bound gate assign)
            (extendGates (bound + 2) rest (extendGate bound gate assign))
            (fresh_gate_support bound gate parts.1) tail.1 one.1
        · exact tail.2 other member

theorem freshSequence_take (count : ℕ) :
    ∀ (bound : ℕ) (gates : List (Gate ℕ)), freshSequence bound gates = true →
      freshSequence bound (gates.take count) = true := by
  induction count with
  | zero =>
      intro bound gates ready
      rfl
  | succ count ih =>
      intro bound gates ready
      cases gates with
      | nil => rfl
      | cons gate rest =>
          have parts : freshGate bound gate = true ∧
              freshSequence (bound + 2) rest = true := by
            simpa only [freshSequence, Bool.and_eq_true] using ready
          change (freshGate bound gate &&
            freshSequence (bound + 2) (rest.take count)) = true
          rw [parts.1, ih (bound + 2) rest parts.2]
          rfl

/-- Finite check of the actual imported 66 gates, starting at fresh ID 9151. -/
theorem cross_allocation_certificate :
    crossGates.length = 66 ∧ freshSequence 9150 crossGates = true := by
  decide +kernel

def crossPrefix (count : ℕ) (assign : ℕ → Bool) : ℕ → Bool :=
  extendGates 9150 (crossGates.take count) assign

def crossExtend (assign : ℕ → Bool) : ℕ → Bool :=
  extendGates 9150 crossGates assign

theorem cross_prefix_invariant (count : ℕ) (assign : ℕ → Bool) :
    (∀ idx, idx ≤ 9150 → crossPrefix count assign idx = assign idx) ∧
      ∀ gate ∈ crossGates.take count,
        gate.formula.eval (crossPrefix count assign) = true := by
  exact extendGates_invariant (crossGates.take count) 9150 assign
    (freshSequence_take count 9150 crossGates cross_allocation_certificate.2)

theorem cross_extend_old (assign : ℕ → Bool) (idx : ℕ) (small : idx ≤ 9150) :
    crossExtend assign idx = assign idx := by
  exact (extendGates_invariant crossGates 9150 assign
    cross_allocation_certificate.2).1 idx small

theorem cross_extend_gates (assign : ℕ → Bool) :
    (assemble crossGates).eval (crossExtend assign) = true := by
  apply (assemble_eval_iff (crossExtend assign) crossGates).mpr
  exact (extendGates_invariant crossGates 9150 assign
    cross_allocation_certificate.2).2

theorem cross_extend_input (assign : ℕ → Bool) :
    crossInput0 (crossExtend assign) = crossInput0 assign := by
  have old_bit (idx : ℕ) (small : idx ≤ 9150) :
      bitValue (crossExtend assign) idx = bitValue assign idx := by
    unfold bitValue literalValue
    rw [cross_extend_old assign idx small]
  simp (disch := omega) only [crossInput0, old_bit]

theorem cross_units_of_value_three (assign : ℕ → Bool)
    (value : crossOutputValue assign = 3) : crossUnits.eval assign = true := by
  apply (cross_units_iff assign).mpr
  apply (seven_bits_three_iff (assign 9217) (assign 9251) (assign 9267)
    (assign 9275) (assign 9279) (assign 9281) (assign 9282)).mp
  simpa only [crossOutputValue, bitValue, positive_literal] using value

/-- Conditional only on the original boundary sum; all auxiliary values are computed. -/
theorem cross_extend_exact_three (assign : ℕ → Bool)
    (input_three : crossInput0 assign = 3) :
    crossFormula.eval (crossExtend assign) = true := by
  have conservation := cross_gates_conservation (crossExtend assign)
    (cross_extend_gates assign)
  have output_three : crossOutputValue (crossExtend assign) = 3 := by
    rw [← conservation, cross_extend_input]
    exact input_three
  rw [cross_formula_eq, CNF.eval_append, Bool.and_eq_true]
  exact ⟨cross_extend_gates assign,
    cross_units_of_value_three (crossExtend assign) output_three⟩

/-- Constructive auxiliary extension for the exact first 903-clause block. -/
theorem cross_auxiliary_extension (assign : ℕ → Bool)
    (input_three : crossInput0 assign = 3) :
    (∀ idx, idx ≤ 9150 → crossExtend assign idx = assign idx) ∧
      crossFormula.eval (crossExtend assign) = true := by
  exact ⟨fun idx small => cross_extend_old assign idx small,
    cross_extend_exact_three assign input_three⟩

#print axioms fresh_gate_support
#print axioms extendGate_sound
#print axioms gate_truth_preserved
#print axioms extendGates_invariant
#print axioms freshSequence_take
#print axioms cross_allocation_certificate
#print axioms cross_prefix_invariant
#print axioms cross_extend_old
#print axioms cross_extend_gates
#print axioms cross_extend_input
#print axioms cross_units_of_value_three
#print axioms cross_extend_exact_three
#print axioms cross_auxiliary_extension

end Packing35.CrossFoldReview
