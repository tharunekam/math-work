import Mathlib

namespace W163.PolarRankSwitch

theorem sharedFirst (a x y z : Bool) :
    ((a ^^ a ^^ a) && (x ^^ y ^^ z)) =
      ((a && x) ^^ (a && y) ^^ (a && z)) := by
  cases a <;> cases x <;> cases y <;> cases z <;> decide

theorem sameColor (a : Bool) : (a ^^ a ^^ a) = a := by
  cases a <;> decide

theorem flatAffine (c x y z : Bool) :
    (c ^^ x ^^ y ^^ z) = ((c ^^ x) ^^ (c ^^ y) ^^ (c ^^ z)) := by
  cases c <;> cases x <;> cases y <;> cases z <;> decide

theorem rankExponent (D r : ℤ) :
    D * (D - 1) - (2 * r * (D - r) + r * (r - 1)) =
      (D - r) * (D - r - 1) := by ring

theorem extensionBudget (m s d : ℕ) (h : (s + 1) * d < m) :
    d < m - s * d := by
  rw [Nat.add_mul, one_mul] at h
  omega

#print axioms sharedFirst
#print axioms sameColor
#print axioms flatAffine
#print axioms rankExponent
#print axioms extensionBudget

end W163.PolarRankSwitch
