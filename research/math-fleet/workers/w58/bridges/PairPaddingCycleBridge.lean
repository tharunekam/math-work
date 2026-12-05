import PairPadding
import OMAReductions.R_Erdos86_erdos_86_R2

/-! Equivalence between the four-edge predicate used for parity-switched
matching extensions and the canonical graph-containment condition. -/

open SimpleGraph

namespace MathFleet.W58.PairPadding

theorem squareFree_iff {V : Type*} (G : SimpleGraph V) :
    SquareFree G ↔ ¬ cycleGraph 4 ⊑ G := by
  constructor
  · rintro h ⟨⟨⟨f, hmap⟩, hinj⟩⟩
    apply h (f 0) (f 1) (f 2) (f 3)
    · intro he
      exact (by decide : (0 : Fin 4) ≠ 2) (hinj he)
    · intro he
      exact (by decide : (1 : Fin 4) ≠ 3) (hinj he)
    · exact @hmap (0 : Fin 4) 1 (by decide)
    · exact @hmap (1 : Fin 4) 2 (by decide)
    · exact @hmap (2 : Fin 4) 3 (by decide)
    · exact @hmap (3 : Fin 4) 0 (by decide)
  · intro h a b c d hac hbd hab hbc hcd hda
    exact h (OMA.R_Erdos86_erdos_86_R2.four_cycle G hab hbc hcd hda hac hbd)

#print axioms squareFree_iff

end MathFleet.W58.PairPadding
