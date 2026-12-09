import Mathlib

namespace Erickson.MiddleExplicit

def red17 (a b : Fin 17) : Bool :=
  [1, 2, 4, 8, 9, 13, 15, 16].contains ((b.val + 17 - a.val) % 17)

def red5 (a b : Fin 5) : Bool :=
  [1, 4].contains ((b.val + 5 - a.val) % 5)

theorem red17_symm : ∀ a b : Fin 17, red17 a b = red17 b a := by decide

theorem red5_symm : ∀ a b : Fin 5, red5 a b = red5 b a := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem no_mono4 :
    ∀ a b c d : Fin 17, a.val < b.val → b.val < c.val → c.val < d.val →
      ¬ (red17 a b = red17 a c ∧ red17 a b = red17 a d ∧
         red17 a b = red17 b c ∧ red17 a b = red17 b d ∧ red17 a b = red17 c d) := by
  decide

theorem no_mono3 :
    ∀ a b c : Fin 5, a.val < b.val → b.val < c.val →
      ¬ (red5 a b = red5 a c ∧ red5 a b = red5 b c) := by decide

#print axioms red17_symm
#print axioms red5_symm
#print axioms no_mono4
#print axioms no_mono3

end Erickson.MiddleExplicit
