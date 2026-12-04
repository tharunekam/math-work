import CounterTemplateInstances35Review
import CounterTerminals35Review

open Std.Sat
namespace Packing35.CounterBlockSemanticsReview
open SignedGateAssemblyReview CounterLedgerConservationReview CounterTemplateInstancesReview
universe u
variable {α : Type u}

private theorem vappend (a : α → Bool) (xs ys : List (Signed α)) :
    value a (xs ++ ys) = value a xs + value a ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp [value, ih, Nat.add_assoc]

private theorem mappedCopies (a : α → Bool) (f : Signed ℕ → Signed α)
    (x : Signed ℕ) (n : ℕ) :
    value a ((copies [x] n).map f) = n * CounterGatesReview.bit (literalValue a (f x)) := by
  induction n with
  | zero => simp [copies, value]
  | succ n ih =>
    simp [copies, value, ih, List.map_append, vappend, Nat.succ_mul, Nat.add_comm]

def areaOutput (f : Signed ℕ → Signed α) : Fin 7 → Signed α := ![f (wire 127), f (wire 159), f (wire 175), f (wire 183), f (wire 187), f (wire 189), f (wire 190)]

theorem area_word (a : α → Bool) (f : Signed ℕ → Signed α) :
    value a (areaTerminal.map f) =
      CounterTerminalsReview.areaWord (fun i => literalValue a (areaOutput f i)) := by
  simp only [areaTerminal, List.map_append, vappend, mappedCopies]
  change _ = CounterGatesReview.bit (literalValue a (f (wire 127))) + 2 * CounterGatesReview.bit (literalValue a (f (wire 159))) + 4 * CounterGatesReview.bit (literalValue a (f (wire 175))) + 8 * CounterGatesReview.bit (literalValue a (f (wire 183))) + 16 * CounterGatesReview.bit (literalValue a (f (wire 187))) + 32 * CounterGatesReview.bit (literalValue a (f (wire 189))) + 64 * CounterGatesReview.bit (literalValue a (f (wire 190)))
  omega

def areaGates (f : Signed ℕ → Signed α) : CNF α :=
  assemble ((relabelLedger f areaLedger).map Prod.snd)

def areaBlock (f : Signed ℕ → Signed α) : CNF α :=
  areaGates f ++ substituteCNF (areaOutput f) CounterTerminalsReview.areaTerminal

/-- These two conditions characterize the whole generated block on a fixed
    assignment. Different formal wires may denote the same signed literal. -/
theorem area_block_iff (a : α → Bool) (f : Signed ℕ → Signed α) :
    (areaBlock f).eval a = true ↔
      (areaGates f).eval a = true ∧ value a (areaBoundary.map f) % 5 = 1 := by
  rw [areaBlock, CNF.eval_append, Bool.and_eq_true, CounterTerminalsReview.area_substitution_iff]
  constructor
  · rintro ⟨gates, terminal⟩
    have total := (area_substituted_conservation f a gates).trans (area_word a f)
    exact ⟨gates, by simpa only [total] using terminal⟩
  · rintro ⟨gates, input⟩
    have total := (area_substituted_conservation f a gates).trans (area_word a f)
    exact ⟨gates, by simpa only [total] using input⟩

def axisOutput (f : Signed ℕ → Signed α) : Fin 6 → Signed α := ![f (wire 96), f (wire 120), f (wire 132), f (wire 138), f (wire 140), f (wire 141)]

theorem axis_word (a : α → Bool) (f : Signed ℕ → Signed α) :
    value a (axisTerminal.map f) =
      CounterTerminalsReview.axisWord (fun i => literalValue a (axisOutput f i)) := by
  simp only [axisTerminal, List.map_append, vappend, mappedCopies]
  change _ = CounterGatesReview.bit (literalValue a (f (wire 96))) + 2 * CounterGatesReview.bit (literalValue a (f (wire 120))) + 4 * CounterGatesReview.bit (literalValue a (f (wire 132))) + 8 * CounterGatesReview.bit (literalValue a (f (wire 138))) + 16 * CounterGatesReview.bit (literalValue a (f (wire 140))) + 32 * CounterGatesReview.bit (literalValue a (f (wire 141)))
  omega

def axisGates (f : Signed ℕ → Signed α) : CNF α :=
  assemble ((relabelLedger f axisLedger).map Prod.snd)

def axisBlock (f : Signed ℕ → Signed α) : CNF α :=
  axisGates f ++ substituteCNF (axisOutput f) CounterTerminalsReview.axisTerminal

/-- These two conditions characterize the whole generated block on a fixed
    assignment. Different formal wires may denote the same signed literal. -/
theorem axis_block_iff (a : α → Bool) (f : Signed ℕ → Signed α) :
    (axisBlock f).eval a = true ↔
      (axisGates f).eval a = true ∧ value a (axisBoundary.map f) = 25 := by
  rw [axisBlock, CNF.eval_append, Bool.and_eq_true, CounterTerminalsReview.axis_substitution_iff]
  constructor
  · rintro ⟨gates, terminal⟩
    have total := (axis_substituted_conservation f a gates).trans (axis_word a f)
    exact ⟨gates, by simpa only [total] using terminal⟩
  · rintro ⟨gates, input⟩
    have total := (axis_substituted_conservation f a gates).trans (axis_word a f)
    exact ⟨gates, by simpa only [total] using input⟩

#print axioms area_word
#print axioms area_block_iff
#print axioms axis_word
#print axioms axis_block_iff
end Packing35.CounterBlockSemanticsReview
