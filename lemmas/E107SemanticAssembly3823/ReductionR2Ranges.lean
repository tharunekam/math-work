import lemmas.E107SemanticAssembly3823.SemanticAssembly
import E107MaskCutA639

/-!
Conditional semantic range reduction, sess-20261211-2010-3823.

The registered parent authors and the sixteen-label geometric obstruction
authors (2d45c8d2546aa171), W9061580/W9061629, b95b, 92ea, a639, and the original
selection, classification, solver, resolution and certificate authors retain
their credit. This package composes the proved semantic bridge with four real
finite refutation hypotheses. It does not assert that those hypotheses have
already been proved or hide them behind an algorithm-success assertion.

Original source annotations below describe their original modules. The source
manifest records the present adaptations: imports and diagnostics are removed,
support data is private, generic type parameters are made explicit, and numeric
options are scoped to declarations. Every mathematical adaptation is checked
again in this module. The original Boolean-dispatch reducer is not resubmitted.
-/

universe u v

namespace E107SemanticAssembly3823.ReductionR2Ranges

/-- Start a certificate with the exact original 9538 clauses and 14 unit clauses.
Only natural-number data is needed by a child importing this reducer. -/
theorem trace_start (i : Nat) (chunks : Nat → Nat × Nat) :
    E107MaskCutA639.Certified i chunks 9552 :=
  E107MaskCutA639.start i chunks

/-- Append a batch whose decidable parent checks have actually been proved. -/
theorem trace_extend (i k : Nat) (chunks : Nat → Nat × Nat) (zs : List Nat)
    (h : E107MaskCutA639.Certified i chunks k)
    (checked : E107MaskCutA639.checks i chunks k zs = true) :
    E107MaskCutA639.Certified i chunks (k + zs.length) :=
  E107MaskCutA639.extend h checked

/-- A certified final empty clause proves the actual semantic case predicate. -/
theorem trace_finalize (i k : Nat) (chunks : Nat → Nat × Nat)
    (h : E107MaskCutA639.Certified i chunks (k + 1))
    (zero : E107MaskCutA639.atId i chunks k = Fleet107.empty) :
    E107Copy91.Refuted i :=
  E107MaskCutA639.finalize h zero

/-- These are the original semantic refutation predicates, partitioned by index. -/
def H1 : Prop := ∀ i : Nat, i < 256 → E107Copy91.Refuted i

def H2 : Prop := ∀ i : Nat, 256 ≤ i → i < 512 → E107Copy91.Refuted i

def H3 : Prop := ∀ i : Nat, 512 ≤ i → i < 768 → E107Copy91.Refuted i

def H4 : Prop := ∀ i : Nat, 768 ≤ i → i < 990 → E107Copy91.Refuted i

theorem all_refuted_of_ranges (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ i : Fin 990, E107Copy91.Refuted i.val := by
  intro i
  by_cases first : i.val < 256
  · exact h1 i.val first
  by_cases second : i.val < 512
  · exact h2 i.val (by omega) second
  by_cases third : i.val < 768
  · exact h3 i.val (by omega) third
  exact h4 i.val (by omega) i.isLt

theorem registered_H2_of_ranges (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 :=
  E107SemanticAssembly3823.registered_H2_of_all_refuted
    (all_refuted_of_ranges h1 h2 h3 h4)

#print axioms trace_start
#print axioms trace_extend
#print axioms trace_finalize
#print axioms all_refuted_of_ranges
#print axioms registered_H2_of_ranges
end E107SemanticAssembly3823.ReductionR2Ranges
