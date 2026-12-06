namespace W163AnchorSuppression
def bx (a b : Bool) : Bool := if a then !b else b
def tri (a b c : Bool) : Bool := bx (bx a b) c

theorem cross_cancel (u c : Bool) : tri u c c = u := by
  cases u <;> cases c <;> decide

theorem opposite_triangles (u c : Bool) :
    tri (!u) c c ≠ tri u c c := by
  cases u <;> cases c <;> decide

theorem complement_three (a b c : Bool) :
    tri (!a) (!b) (!c) = !(tri a b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem zero_star (a : Bool) : tri false false a = a := by
  cases a <;> decide

theorem three_faces_force_four (a b c d e f t : Bool) :
    tri a b d = t → tri a c e = t → tri b c f = t →
    tri d e f = t := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases t <;> decide

-- Abstract quotient graph, independent of any choice of vector-space library.
def anchorGraph {V Q : Type} [DecidableEq Q]
    (q : V → Q) (zero : Q) (base : Q → Q → Bool)
    (f : V → V → Bool) (x y : V) : Bool :=
  if q x = q y then
    if q x = zero then !(f x y) else f x y
  else base (q x) (q y)

theorem inside_anchor_edge {V Q : Type} [DecidableEq Q]
    (q : V → Q) (zero : Q) (base : Q → Q → Bool) (f : V → V → Bool)
    {x y : V} (hx : q x = zero) (hy : q y = zero) :
    anchorGraph q zero base f x y = !(f x y) := by
  simp [anchorGraph, hx, hy]

theorem inside_anchor_triangle {V Q : Type} [DecidableEq Q]
    (q : V → Q) (zero : Q) (base : Q → Q → Bool) (f : V → V → Bool)
    {x y z : V} (hx : q x = zero) (hy : q y = zero) (hz : q z = zero) :
    tri (anchorGraph q zero base f x y) (anchorGraph q zero base f x z)
      (anchorGraph q zero base f y z) = !(tri (f x y) (f x z) (f y z)) := by
  simp only [inside_anchor_edge q zero base f hx hy,
    inside_anchor_edge q zero base f hx hz, inside_anchor_edge q zero base f hy hz]
  exact complement_three (f x y) (f x z) (f y z)

theorem two_anchor_obstruction {V Q : Type} [DecidableEq Q]
    (q : V → Q) (zero : Q) (base : Q → Q → Bool) (f : V → V → Bool)
    {x y z w : V} (hx : q x = zero) (hy : q y = zero)
    (hz : q z ≠ zero) (hzw : q z = q w) (hsame : f x y = f z w) :
    tri (anchorGraph q zero base f x y) (anchorGraph q zero base f x z)
      (anchorGraph q zero base f y z) ≠
    tri (anchorGraph q zero base f z w) (anchorGraph q zero base f x z)
      (anchorGraph q zero base f x w) := by
  have hw : q w ≠ zero := fun h => hz (hzw.trans h)
  have h1 : q x ≠ q z := fun h => hz (h.symm.trans hx)
  have h2 : q y ≠ q z := fun h => hz (h.symm.trans hy)
  have h3 : q x ≠ q w := fun h => hw (h.symm.trans hx)
  have e1 := inside_anchor_edge q zero base f hx hy
  have e2 : anchorGraph q zero base f x z = base zero (q z) := by
    calc
      anchorGraph q zero base f x z = base (q x) (q z) := by simp [anchorGraph, h1]
      _ = base zero (q z) := by rw [hx]
  have e3 : anchorGraph q zero base f y z = base zero (q z) := by
    calc
      anchorGraph q zero base f y z = base (q y) (q z) := by simp [anchorGraph, h2]
      _ = base zero (q z) := by rw [hy]
  have e4 : anchorGraph q zero base f x w = base zero (q z) := by
    calc
      anchorGraph q zero base f x w = base (q x) (q w) := by simp [anchorGraph, h3]
      _ = base zero (q z) := by rw [hx, ← hzw]
  have e5 : anchorGraph q zero base f z w = f z w := by
    simp [anchorGraph, hzw, hw]
  simp only [e1, e2, e3, e4, e5, hsame]
  exact opposite_triangles (f z w) (base zero (q z))

theorem one_anchor_triangle {V Q : Type} [DecidableEq Q]
    (q : V → Q) (zero : Q) (base : Q → Q → Bool) (f : V → V → Bool)
    {x y z : V} (hx : q x = zero) (hy : q y ≠ zero) (hz : q z ≠ zero)
    (hyz : q y ≠ q z) (hstar : ∀ u : Q, base zero u = false) :
    tri (anchorGraph q zero base f x y) (anchorGraph q zero base f x z)
      (anchorGraph q zero base f y z) = base (q y) (q z) := by
  have h1 : q x ≠ q y := fun h => hy (h.symm.trans hx)
  have h2 : q x ≠ q z := fun h => hz (h.symm.trans hx)
  have e1 : anchorGraph q zero base f x y = false := by
    calc
      anchorGraph q zero base f x y = base (q x) (q y) := by simp [anchorGraph, h1]
      _ = false := by rw [hx, hstar]
  have e2 : anchorGraph q zero base f x z = false := by
    calc
      anchorGraph q zero base f x z = base (q x) (q z) := by simp [anchorGraph, h2]
      _ = false := by rw [hx, hstar]
  have e3 : anchorGraph q zero base f y z = base (q y) (q z) := by
    simp [anchorGraph, hyz]
  simp only [e1, e2, e3, zero_star]

#print axioms inside_anchor_edge
#print axioms inside_anchor_triangle
#print axioms two_anchor_obstruction
#print axioms one_anchor_triangle
#print axioms cross_cancel
#print axioms opposite_triangles
#print axioms complement_three
#print axioms zero_star
#print axioms three_faces_force_four
-- Affine-edge translation and quadratic-cube identities.
theorem affine_edge_triangle (a b c x y z u : Bool) :
    tri (bx a x) (bx b y) (bx c (bx z u)) =
      bx (tri a b c) (bx (tri x y z) u) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> cases u <;> decide

theorem constant_faces_iff (base du dv : Bool) :
    (base = bx base du ∧ base = bx base dv ∧ base = bx (bx base du) dv) ↔
      du = false ∧ dv = false := by
  cases base <;> cases du <;> cases dv <;> decide

theorem quadratic_cube_parity (a b c ab ac bc abc : Bool) :
    tri abc ab c = bx (tri ac a c) (tri bc b c) →
      bx (tri a b c) (tri ab ac (bx bc abc)) = false := by
  cases a <;> cases b <;> cases c <;> cases ab <;> cases ac <;> cases bc <;> cases abc <;> decide

theorem no_anisotropic_three_cube :
    ¬ (tri true true true = bx (tri true true true) (tri true true true)) := by
  decide

#print axioms affine_edge_triangle
#print axioms constant_faces_iff
#print axioms quadratic_cube_parity
#print axioms no_anisotropic_three_cube

end W163AnchorSuppression
