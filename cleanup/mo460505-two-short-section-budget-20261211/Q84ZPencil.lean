import Mathlib

namespace MO460505.Q84ZPencil

-- A nonexceptional plane through the multiplicity-six chart has
-- at least three singleton incidences; the row-line bound gives at most three.
theorem ordinary_z_plane (a h : ℤ)
    (ha : a ≤ 3) (hh : 0 ≤ h) (hlocal : 4 + h = 1 + a) :
    a = 3 ∧ h = 0 := by omega

-- Of six planes through z, at most four belong to exceptional pairs.
theorem two_ordinary (n special : ℤ)
    (h : n + special = 6) (hs : special ≤ 4) : 2 ≤ n := by omega

-- A plane missing z in an exceptional pair consumes at least three
-- extra high incidences. Two such planes exceed the entire surplus.
theorem exceptional_missing (m surplus : ℤ)
    (hs : surplus = 3) (hm : 3 * m ≤ surplus) : m ≤ 1 := by omega

-- Six of fifteen dual lines lie in z-perp; the others meet it once.
-- Two distinct double points globally, at least one in z-perp.
theorem dual_slice (s c : ℤ)
    (hc : 1 ≤ c ∧ c ≤ 2) (hinc : s + 2*c = 6*4 + 9) :
    s = 29 ∨ s = 31 := by omega

end MO460505.Q84ZPencil

#print axioms MO460505.Q84ZPencil.ordinary_z_plane
#print axioms MO460505.Q84ZPencil.two_ordinary
#print axioms MO460505.Q84ZPencil.exceptional_missing
#print axioms MO460505.Q84ZPencil.dual_slice
