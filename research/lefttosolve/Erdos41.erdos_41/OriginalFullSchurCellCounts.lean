module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import FullSchurCellCounts

@[expose] public section
namespace Erdos41.OriginalFullSchurCellCounts
open scoped BigOperators

/-- The single unmarked physical palette charges canonical nonnegative-cell
records at their exact binomial/product multiplicities, and every native hole. -/
theorem actual (A : Set Nat) (B : NtupleCondition A 3) (T : Nat) (width : 0<T)
    (F : Finset (Nat × Nat)) (order : ∀ p∈F,p.1≤p.2) :
    (∑ p ∈ F,FullSchurCellCounts.cost (fun k => (SchurCellPacking.cell A T k).card) p.1 p.2)+
      (FullSchurCellPalette.occupied A T).card≤3*T-2 := by
  have changeSum := Finset.sum_congr rfl (fun p hp =>
    FullSchurCellCounts.formula A T p.1 p.2 (order p hp))
  rw [←changeSum]
  exact FullSchurCellPalette.joint A B T width F

end Erdos41.OriginalFullSchurCellCounts
#print axioms Erdos41.OriginalFullSchurCellCounts.actual
