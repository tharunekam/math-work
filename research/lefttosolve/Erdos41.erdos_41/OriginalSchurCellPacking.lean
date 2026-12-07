module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import SchurCellPacking

@[expose] public section
namespace Erdos41.OriginalSchurCellPacking
open scoped BigOperators

/-- True ordinary triple uniqueness bounds all signed Schur-cell incidences,
including collections whose targets lie in arbitrarily many disjoint shells. -/
theorem budget (A : Set Nat) (B : NtupleCondition A 3) (T : Nat) (F : Finset (Nat × Nat))
    (positive : ∀ p∈F,0<p.1 ∧ 0<p.2) :
    (∑ p ∈ F,(SchurCellPacking.cell A T p.1).card*((SchurCellPacking.cell A T p.2).card*
      (SchurCellPacking.cell A T (p.1+p.2)).card))≤2*(3*T-2) :=
  SchurCellPacking.budget A B T F positive

end Erdos41.OriginalSchurCellPacking
#print axioms Erdos41.OriginalSchurCellPacking.budget
