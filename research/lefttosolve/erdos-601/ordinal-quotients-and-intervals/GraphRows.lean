import Ray
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace OrdinalRay

open SimpleGraph

/-- A disjoint collection of copies of the same graph, with an edge only
between points in the same row. -/
def graphRows (I : Type*) {V : Type*} (G : SimpleGraph V) : SimpleGraph (I ×ₗ V) where
  Adj x y := (ofLex x).1 = (ofLex y).1 ∧ G.Adj (ofLex x).2 (ofLex y).2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

/-- A ray in a disjoint collection of graphs lies entirely in one row. -/
theorem ray_of_graphRows {I V : Type*} (G : SimpleGraph V) :
    HasRay (graphRows I G) → HasRay G := by
  rintro ⟨f, inj, edges⟩
  have row (n : ℕ) : (ofLex (f n)).1 = (ofLex (f 0)).1 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (edges n).1.symm.trans ih
  refine ⟨fun n => (ofLex (f n)).2, ?_, fun n => (edges n).2⟩
  intro i j eq
  apply inj
  exact congrArg toLex (Prod.ext ((row i).trans (row j).symm) eq)

/-- The section of an independent set in a row is independent in the
original graph. -/
theorem independent_graphRows_section {I V : Type*} (G : SimpleGraph V)
    (S : Set (I ×ₗ V)) (indep : (graphRows I G).IsIndepSet S) (i : I) :
    G.IsIndepSet {x : V | toLex (i,x) ∈ S} := by
  apply (isIndepSet_iff G).mpr
  intro x hx y hy ne edge
  apply (isIndepSet_iff _).mp indep hx hy _ ⟨rfl, edge⟩
  intro eq
  exact ne (congrArg (fun z : I ×ₗ V => (ofLex z).2) eq)

end OrdinalRay

#print axioms OrdinalRay.ray_of_graphRows
#print axioms OrdinalRay.independent_graphRows_section
