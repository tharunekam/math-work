import CounterGates35Review

/-!
Signed substitution and conjunction assembly for the exact primitive counter
schemas. Repeated variables and complemented inputs are permitted: no map here
has an injectivity hypothesis. The concrete example retains all fourteen saved
clauses, including tautological clauses, duplicate literals and duplicate rows.

This source is newly prepared and uncompiled. The imported gate source has a
separate genuine successful six-report audit in bridge V3. No weighted-network,
fresh-output extension, geometry, complete-CNF or target conclusion is asserted.
-/

open Std.Sat

namespace Packing35.SignedGateAssemblyReview

universe u v

abbrev Signed (α : Type u) := α × Bool

def literalValue {α : Type u} (assign : α → Bool) (lit : Signed α) : Bool :=
  assign lit.1 == lit.2

def substituteLiteral {α : Type u} {β : Type v}
    (substitution : α → Signed β) (lit : Signed α) : Signed β :=
  ((substitution lit.1).1,
   if lit.2 then (substitution lit.1).2 else !(substitution lit.1).2)

def substituteClause {α : Type u} {β : Type v}
    (substitution : α → Signed β) (clause : CNF.Clause α) : CNF.Clause β :=
  clause.map (substituteLiteral substitution)

def substituteCNF {α : Type u} {β : Type v}
    (substitution : α → Signed β) (formula : CNF α) : CNF β :=
  ⟨formula.clauses.map (substituteClause substitution)⟩

theorem substituteLiteral_eval {α : Type u} {β : Type v}
    (substitution : α → Signed β) (assign : β → Bool) (lit : Signed α) :
    literalValue assign (substituteLiteral substitution lit) =
      (literalValue assign (substitution lit.1) == lit.2) := by
  rcases lit with ⟨i, polarity⟩
  change (assign (substitution i).1 ==
      (if polarity then (substitution i).2 else !(substitution i).2)) =
    ((assign (substitution i).1 == (substitution i).2) == polarity)
  cases polarity <;> cases (substitution i).2 <;>
    cases (assign (substitution i).1) <;> rfl

theorem substituteClause_eval {α : Type u} {β : Type v}
    (substitution : α → Signed β) (assign : β → Bool) (clause : CNF.Clause α) :
    (substituteClause substitution clause).eval assign =
      clause.eval (fun i => literalValue assign (substitution i)) := by
  induction clause with
  | nil => rfl
  | cons lit rest ih =>
      change (literalValue assign (substituteLiteral substitution lit) ||
        (substituteClause substitution rest).eval assign) =
        ((literalValue assign (substitution lit.1) == lit.2) ||
          CNF.Clause.eval (fun i => literalValue assign (substitution i)) rest)
      rw [substituteLiteral_eval, ih]

theorem substituteCNF_eval {α : Type u} {β : Type v}
    (substitution : α → Signed β) (assign : β → Bool) (formula : CNF α) :
    (substituteCNF substitution formula).eval assign =
      formula.eval (fun i => literalValue assign (substitution i)) := by
  simp only [substituteCNF, CNF.eval, Array.all_map, Function.comp_def,
    substituteClause_eval]

def halfInstance {α : Type u} (a b sum carry : Signed α) : CNF α :=
  substituteCNF ![a, b, sum, carry] CounterGatesReview.halfFormula

def fullInstance {α : Type u} (a b c sum carry : Signed α) : CNF α :=
  substituteCNF ![a, b, c, sum, carry] CounterGatesReview.fullFormula

theorem halfInstance_iff {α : Type u} (assign : α → Bool)
    (a b sum carry : Signed α) :
    (halfInstance a b sum carry).eval assign = true ↔
      literalValue assign sum = Bool.xor (literalValue assign a) (literalValue assign b) ∧
      literalValue assign carry = (literalValue assign a && literalValue assign b) := by
  have assignment :
      (fun i : Fin 4 => literalValue assign (![a, b, sum, carry] i)) =
        ![literalValue assign a, literalValue assign b,
          literalValue assign sum, literalValue assign carry] := by
    funext i
    fin_cases i <;> rfl
  rw [halfInstance, substituteCNF_eval, assignment]
  exact CounterGatesReview.half_formula_iff _ _ _ _

theorem fullInstance_iff {α : Type u} (assign : α → Bool)
    (a b c sum carry : Signed α) :
    (fullInstance a b c sum carry).eval assign = true ↔
      literalValue assign sum =
        Bool.xor (Bool.xor (literalValue assign a) (literalValue assign b))
          (literalValue assign c) ∧
      literalValue assign carry =
        ((literalValue assign a && literalValue assign b) ||
         (literalValue assign a && literalValue assign c) ||
         (literalValue assign b && literalValue assign c)) := by
  have assignment :
      (fun i : Fin 5 => literalValue assign (![a, b, c, sum, carry] i)) =
        ![literalValue assign a, literalValue assign b, literalValue assign c,
          literalValue assign sum, literalValue assign carry] := by
    funext i
    fin_cases i <;> rfl
  rw [fullInstance, substituteCNF_eval, assignment]
  exact CounterGatesReview.full_formula_iff _ _ _ _ _

inductive Gate (α : Type u)
  | half (a b sum carry : Signed α)
  | full (a b c sum carry : Signed α)

def Gate.formula {α : Type u} : Gate α → CNF α
  | .half a b sum carry => halfInstance a b sum carry
  | .full a b c sum carry => fullInstance a b c sum carry

def Gate.arithmetic {α : Type u} (assign : α → Bool) : Gate α → Prop
  | .half a b sum carry =>
      CounterGatesReview.bit (literalValue assign a) +
        CounterGatesReview.bit (literalValue assign b) =
      CounterGatesReview.bit (literalValue assign sum) +
        2 * CounterGatesReview.bit (literalValue assign carry)
  | .full a b c sum carry =>
      CounterGatesReview.bit (literalValue assign a) +
        CounterGatesReview.bit (literalValue assign b) +
        CounterGatesReview.bit (literalValue assign c) =
      CounterGatesReview.bit (literalValue assign sum) +
        2 * CounterGatesReview.bit (literalValue assign carry)

theorem gate_arithmetic {α : Type u} (assign : α → Bool) (gate : Gate α)
    (satisfied : gate.formula.eval assign = true) : gate.arithmetic assign := by
  cases gate with
  | half a b sum carry =>
      have relation := (halfInstance_iff assign a b sum carry).mp satisfied
      exact CounterGatesReview.half_addition
        (literalValue assign a) (literalValue assign b)
        (literalValue assign sum) (literalValue assign carry)
        ((CounterGatesReview.half_formula_iff _ _ _ _).mpr relation)
  | full a b c sum carry =>
      have relation := (fullInstance_iff assign a b c sum carry).mp satisfied
      exact CounterGatesReview.full_addition
        (literalValue assign a) (literalValue assign b) (literalValue assign c)
        (literalValue assign sum) (literalValue assign carry)
        ((CounterGatesReview.full_formula_iff _ _ _ _ _).mpr relation)

def assemble {α : Type u} : List (Gate α) → CNF α
  | [] => CNF.empty
  | gate :: rest => gate.formula ++ assemble rest

theorem assemble_eval_iff {α : Type u} (assign : α → Bool) (gates : List (Gate α)) :
    (assemble gates).eval assign = true ↔
      ∀ gate ∈ gates, gate.formula.eval assign = true := by
  induction gates with
  | nil => simp [assemble]
  | cons gate rest ih =>
      rw [assemble, CNF.eval_append, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨head, tail⟩ other member
        rcases List.mem_cons.mp member with rfl | member
        · exact head
        · exact tail other member
      · intro all
        exact ⟨all gate (by simp),
          fun other member => all other (List.mem_cons_of_mem gate member)⟩

theorem assemble_arithmetic {α : Type u} (assign : α → Bool)
    (gates : List (Gate α)) (satisfied : (assemble gates).eval assign = true) :
    ∀ gate ∈ gates, gate.arithmetic assign := by
  intro gate member
  exact gate_arithmetic assign gate ((assemble_eval_iff assign gates).mp satisfied gate member)

/-- Actual ledger gate 129, the first q0_axis0 gate: the second input is repeated. -/
def concreteGate : Gate ℕ :=
  .full (3125, false) (3124, false) (3124, false) (9409, true) (9410, true)

/-- Exact ordered base-CNF rows 62339..62352. No row or literal is deduplicated. -/
def concreteFormula : CNF ℕ :=
  ⟨#[
    [(3125, false), (3124, false), (3124, false), (9409, false)],
    [(3125, false), (3124, false), (3124, true), (9409, true)],
    [(3125, false), (3124, true), (3124, false), (9409, true)],
    [(3125, false), (3124, true), (3124, true), (9409, false)],
    [(3125, true), (3124, false), (3124, false), (9409, true)],
    [(3125, true), (3124, false), (3124, true), (9409, false)],
    [(3125, true), (3124, true), (3124, false), (9409, false)],
    [(3125, true), (3124, true), (3124, true), (9409, true)],
    [(3125, true), (3124, true), (9410, true)],
    [(3125, true), (3124, true), (9410, true)],
    [(3124, true), (3124, true), (9410, true)],
    [(3125, false), (3124, false), (9410, false)],
    [(3125, false), (3124, false), (9410, false)],
    [(3124, false), (3124, false), (9410, false)]
  ]⟩

theorem concrete_formula_eq : concreteFormula = concreteGate.formula := by
  have rows : concreteFormula.clauses.toList = concreteGate.formula.clauses.toList := by
    simp only [concreteFormula, concreteGate, Gate.formula, fullInstance,
      substituteCNF, Array.toList_map]
    decide
  exact congrArg (fun clauses : Array (CNF.Clause ℕ) => (⟨clauses⟩ : CNF ℕ))
    (Array.toList_inj.mp rows)

theorem concrete_outputs (assign : ℕ → Bool) :
    concreteFormula.eval assign = true ↔
      assign 9409 = !(assign 3125) ∧ assign 9410 = !(assign 3124) := by
  rw [concrete_formula_eq]
  change (fullInstance (3125, false) (3124, false) (3124, false)
    (9409, true) (9410, true)).eval assign = true ↔ _
  rw [fullInstance_iff]
  cases first : assign 3125 <;> cases repeated : assign 3124 <;>
    simp [literalValue, first, repeated]

theorem concrete_arithmetic (assign : ℕ → Bool)
    (satisfied : concreteFormula.eval assign = true) :
    CounterGatesReview.bit (!(assign 3125)) +
      2 * CounterGatesReview.bit (!(assign 3124)) =
    CounterGatesReview.bit (assign 9409) +
      2 * CounterGatesReview.bit (assign 9410) := by
  obtain ⟨sum, carry⟩ := (concrete_outputs assign).mp satisfied
  rw [sum, carry]

#print axioms substituteLiteral_eval
#print axioms substituteClause_eval
#print axioms substituteCNF_eval
#print axioms halfInstance_iff
#print axioms fullInstance_iff
#print axioms gate_arithmetic
#print axioms assemble_eval_iff
#print axioms assemble_arithmetic
#print axioms concrete_formula_eq
#print axioms concrete_outputs
#print axioms concrete_arithmetic

end Packing35.SignedGateAssemblyReview
