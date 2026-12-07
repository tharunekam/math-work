module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import FullSchurCellPalette

@[expose] public section
namespace Erdos41.OriginalFullSchurCellPalette
open scoped BigOperators

/-- Nonnegative coarse Schur triples, including the zero-cell contributions,
and genuine native sites share a palette of length 3T−2. -/
theorem joint (A : Set Nat) (B : NtupleCondition A 3) (T : Nat)
    (width : 0<T) (F : Finset (Nat × Nat)) :
    (∑ p ∈ F,(FullSchurCellPalette.records A T p.1 p.2).card)+
      (FullSchurCellPalette.occupied A T).card≤3*T-2 :=
  FullSchurCellPalette.joint A B T width F

end Erdos41.OriginalFullSchurCellPalette
#print axioms Erdos41.OriginalFullSchurCellPalette.joint
