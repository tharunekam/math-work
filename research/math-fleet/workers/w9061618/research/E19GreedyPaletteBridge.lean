import E19TwoPassGreedy
import E19PaletteDecision

namespace E19GreedyPaletteBridge

theorem covered {rows : List Nat} (ok : E19TwoPassGreedy.accepts rows = true) :
    E19PaletteDecision.Covered rows := by
  obtain ⟨c,perm,_,good⟩ := E19TwoPassGreedy.sound ok
  exact Or.inr (Or.inr ⟨_,c,perm,good⟩)

theorem covers {bank : List (List Nat)} (verified : bank.all E19TwoPassGreedy.accepts = true) :
    ∀ rows ∈ bank, E19PaletteDecision.Covered rows :=
  fun rows member => covered (List.all_eq_true.mp verified rows member)

end E19GreedyPaletteBridge
#print axioms E19GreedyPaletteBridge.covered
#print axioms E19GreedyPaletteBridge.covers
