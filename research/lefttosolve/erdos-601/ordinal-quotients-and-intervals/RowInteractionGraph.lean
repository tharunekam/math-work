import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Prod.Lex

namespace OrdinalRay

open SimpleGraph

/-- Two distinct rows interact when an edge of the original graph runs
between them. The vertices witnessing different interactions may differ. -/
def rowInteraction {I V : Type} (G : SimpleGraph (I ×ₗ V)) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))
  symm := ⟨fun _ _ ⟨ne, x, y, edge⟩ => ⟨ne.symm, y, x, edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end OrdinalRay
