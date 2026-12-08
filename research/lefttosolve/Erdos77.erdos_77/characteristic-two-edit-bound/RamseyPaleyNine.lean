import Mathlib

namespace Erdos77PaleyNine

/-- The two-direction affine graph of order nine is the 3-by-3 rook graph. -/
def edge (i j : Fin 9) : Bool :=
  decide (i.val/3=j.val/3 ∨ i.val%3=j.val%3)

def bits (m : Fin 512) (i : Fin 9) : Bool := m.val.testBit i.val

def cliqueMaskCost (m : Fin 512) : ℕ :=
  (Finset.univ.filter fun p : Fin 9 × Fin 9 =>
    p.1 < p.2 ∧ edge p.1 p.2 ≠ (bits m p.1 && bits m p.2)).card

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem all_masks_cost_fifteen (m : Fin 512) : 15≤cliqueMaskCost m :=
  (by decide +kernel : ∀ t : Fin 512, 15≤cliqueMaskCost t) m

theorem line_attains_fifteen : cliqueMaskCost 7=15 := by decide +kernel

end Erdos77PaleyNine
#print axioms Erdos77PaleyNine.all_masks_cost_fifteen
#print axioms Erdos77PaleyNine.line_attains_fifteen
