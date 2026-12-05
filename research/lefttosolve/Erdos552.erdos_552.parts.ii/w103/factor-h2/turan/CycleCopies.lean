import GraphCut
import SimpleFour

/-! Connect the explicit four-vertex condition to a non-induced mathlib cycle copy. -/
namespace Ramsey552.CycleCopies
open SimpleGraph EdgePentagons SimpleFour

theorem literal_of_free {V : Type} (G : SimpleGraph V) (h : (cycleGraph 4).Free G) :
    ¬LiteralFour.HasFour G.Adj := by
  rintro ⟨a,b,c,d,_,ac,_,_,bd,_,ab,bc,cd,da⟩
  exact h (GraphCut.cycle_four_of_two_common G ac bd ab bc.symm da.symm cd)

theorem native_free {V : Type} (g : Graph V) : (cycleGraph 4).Free (asSimple g) := by
  rintro ⟨f⟩
  have ac : f 0 ≠ f 2 := fun eq => (by decide : (0:Fin 4)≠2) (f.injective eq)
  apply (by decide : (1:Fin 4)≠3)
  apply f.injective
  exact g.unique ac
    (f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide))
    (f.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide))
    (f.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide))
    (f.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide))

theorem equivalence {V : Type} (G : SimpleGraph V) :
    (cycleGraph 4).Free G ↔ ¬LiteralFour.HasFour G.Adj := by
  refine ⟨literal_of_free G,?_⟩
  intro free
  simpa only [asSimple_ofSimple] using native_free (ofSimple G free)

#print axioms equivalence
end Ramsey552.CycleCopies
