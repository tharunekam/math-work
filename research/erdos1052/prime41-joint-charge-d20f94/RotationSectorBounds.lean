import RotationPowerCells
import RotationSectorCut

/-! Lower bounds on the exponent of 41 for both unanchored Euler windows. -/

namespace Erdos1052.RotationSectorBounds

open RotationSectorCut

private abbrev Cell (a b s k : Nat) :=
  2^k*b^s < a^s ∧ a^s < 2^(k+1)*b^s

private theorem weakUpper (a b : Nat) (h : a < 2^(0+1)*b) : a ≤ 2*b :=
  Nat.le_of_lt h

private theorem assemble (s l h w : Nat) (es : s = S) (el : l = L) (eh : h = H) (ew : w = W)
    (slope : Cell 41 32 s l) (shift : Cell 5 4 s h) (cap : Cell 100006 100000 s w)
    (recip : ((2:Nat)^761)^s < 2^(0+1)*(2^761-1)^s) : PowerCells := by
  have upper := weakUpper _ _ recip
  subst s l h w
  exact of_ratio_cells slope shift cap.2 upper

/-- The three dyadic ratio cells and the short lower correction, all checked
by kernel computation on bounded-size mantissas. -/
theorem certifiedCells : PowerCells :=
  @assemble RotationPowerCells.scale
    357552004618083693165971307522 321928094887362347870319429489 86559105706133573143891833
    rfl rfl rfl rfl RotationPowerCells.slope_cell RotationPowerCells.shift_cell
    RotationPowerCells.cap_cell RotationPowerCells.reciprocal_cell.2

/-- In an unshifted window the exponent is either zero or at least 1,047,649. -/
theorem unshifted {B v r : Nat} (vpos : 1 ≤ v) (interval : EulerWindow 1 B v r) :
    1047649 ≤ v :=
  unshifted_minimum certifiedCells vpos interval

/-- Stripping a factor of five gives an exponent of at least 806,816. -/
theorem shifted {B v r : Nat} (interval : EulerWindow 5 B v r) :
    806816 ≤ v :=
  shifted_minimum certifiedCells interval

private theorem lowerCapAt (s w : Nat) (es : s=S) (ew : w=W)
    (h : Cell 100006 100000 s w) : 2^W*100000^S < (100006:Nat)^S := by
  subst s w
  exact h.1

private theorem lowerCap : 2^W*100000^S < (100006:Nat)^S :=
  @lowerCapAt RotationPowerCells.scale 86559105706133573143891833 rfl rfl RotationPowerCells.cap_cell

/-- The first unshifted exponent is attained by the relaxed inequality. -/
theorem unshifted_first : EulerWindow 1 0 1047649 5612834 := by
  apply interiorWindow (k:=0) (off:=0) certifiedCells
  · simp
  · simp
  · exact lowerCap
  · decide +kernel
  · decide +kernel

/-- The first shifted exponent is attained by the relaxed inequality. -/
theorem shifted_first : EulerWindow 5 0 806816 4322561 := by
  apply interiorWindow (k:=2) (off:=H) certifiedCells certifiedCells.shiftLo certifiedCells.shiftHi lowerCap
  · decide +kernel
  · decide +kernel

end Erdos1052.RotationSectorBounds
