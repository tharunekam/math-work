import PrimeOrders
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! The order constructions expressed on Mathlib simple graphs, with their ordinary degrees. -/
namespace Ramsey552.GraphOrderConstruction
open SimpleGraph

def toSimple {V : Type} (g : EdgePentagons.Graph V) : SimpleGraph V where
  Adj := g.adj
  symm := ⟨fun _ _ h => g.symm h⟩
  loopless := ⟨g.loopless⟩

theorem no_four {V : Type} (g : EdgePentagons.Graph V) :
    ¬ (cycleGraph 4).IsContained (toSimple g) := by
  rintro ⟨copy⟩
  have distinct : copy 0 ≠ copy 2 := fun h => (by decide : (0:Fin 4) ≠ 2) (copy.injective h)
  have eq : copy 1=copy 3 := g.unique distinct
    (copy.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide))
    (copy.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide))
    (copy.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide))
    (copy.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide))
  exact (by decide : (1:Fin 4) ≠ 3) (copy.injective eq)

theorem degree {V : Type} [Fintype V] (g : EdgePentagons.Graph V)
    [DecidableRel (toSimple g).Adj] {k : Nat} (regular : RegularOrders.Degree g k) (v : V) :
    (toSimple g).degree v=k := by
  classical
  obtain ⟨f,inj,onto⟩ := regular v
  let H := toSimple g
  let phi : Fin k → H.neighborSet v := fun i => ⟨f i,(onto _).mpr ⟨i,rfl⟩⟩
  have bij : Function.Bijective phi := by
    constructor
    · intro i j h;exact inj i j (congrArg Subtype.val h)
    · intro y
      obtain ⟨i,hi⟩ := (onto y.val).mp y.property
      exact ⟨i,Subtype.ext hi⟩
  exact (H.card_neighborSet_eq_degree v).symm.trans
    ((Fintype.card_congr (Equiv.ofBijective phi bij)).symm.trans (Fintype.card_fin k))

theorem realize {k n : Nat} (existsAt : RegularOrders.ExistsAt k n) :
    ∃ G : SimpleGraph (Fin n), ¬ (cycleGraph 4).IsContained G ∧
      ∀ [DecidableRel G.Adj] (v : Fin n), G.degree v=k := by
  obtain ⟨g,hg⟩ := existsAt
  refine ⟨toSimple g,no_four g,?_⟩
  intro inst v
  exact degree g hg v

#print axioms no_four
#print axioms degree
#print axioms realize
end Ramsey552.GraphOrderConstruction
