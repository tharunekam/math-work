import PlanarDeck

/-! In a convex quadruple of a planar signotope, the middle point determines the sign. -/

namespace W140Convex
open W126Planar

private theorem area_cycle (a b c : Int × Int) :
    W126Triangle.area b c a = W126Triangle.area a b c := by
  simp only [W126Triangle.area]
  grind

private theorem area_flip (a b c : Int × Int) :
    W126Triangle.area a c b = -W126Triangle.area a b c := by
  simp only [W126Triangle.area]
  grind

private theorem cycle (p : Points) (a b c : Vertex) :
    positive p b c a = positive p a b c := by
  change decide (0 < W126Triangle.area (p b) (p c) (p a)) = _
  rw [area_cycle]
  rfl

private theorem flip (p : Points) (a b c : Vertex)
    (nz : W126Triangle.area (p a) (p b) (p c) ≠ 0) :
    positive p a c b = !(positive p a b c) := by
  change decide (0 < W126Triangle.area (p a) (p c) (p b)) =
    !(decide (0 < W126Triangle.area (p a) (p b) (p c)))
  rw [area_flip]
  by_cases pos : 0 < W126Triangle.area (p a) (p b) (p c) <;> simp [pos] <;> omega

private theorem regularTriple {p : Points} (r : Realizes p) {a b c : Vertex}
    (sub : [a,b,c].Sublist (List.finRange 15)) :
    W126Triangle.area (p a) (p b) (p c) ≠ 0 := by
  exact of_decide_eq_true (r.generalPosition [a,b,c] sub rfl)

private theorem fourBits (x y z w : Bool)
    (packet : (((x == y) && (y == z)) || ((x == y) && (z == w)) ||
      ((y == z) && (z == w))) = true)
    (empty : (((w && y && !x) || (!w && x && !y)) ||
      (!w && z && x) || (w && !x && !z)) = false) : x = y ∧ z = w := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

theorem fourMiddle {p : Points} (r : Realizes p) {xs : List Vertex}
    (all : xs.Sublist (List.finRange 15)) (noInside : ¬ W126Triangle.HasInterior p xs)
    {a b c d : Vertex} (sub : [a,b,c,d].Sublist xs) :
    positive p a b c = positive p a b d ∧ positive p a c d = positive p b c d := by
  have four := sub.trans all
  have sub_x : [a,b,c].Sublist [a,b,c,d] := .cons_cons a (.cons_cons b (.cons_cons c (.cons d (.slnil))))
  have x := regularTriple r (sub_x.trans four)
  have sub_y : [a,b,d].Sublist [a,b,c,d] := .cons_cons a (.cons_cons b (.cons c (.cons_cons d (.slnil))))
  have y := regularTriple r (sub_y.trans four)
  have sub_z : [a,c,d].Sublist [a,b,c,d] := .cons_cons a (.cons b (.cons_cons c (.cons_cons d (.slnil))))
  have z := regularTriple r (sub_z.trans four)
  have sub_w : [b,c,d].Sublist [a,b,c,d] := .cons a (.cons_cons b (.cons_cons c (.cons_cons d (.slnil))))
  have w := regularTriple r (sub_w.trans four)
  have no : W126Triangle.detectsFour (W126Triangle.orient p) [a,b,c,d] = false := by
    cases e : W126Triangle.detectsFour (W126Triangle.orient p) [a,b,c,d] with
    | false => rfl
    | true => exact False.elim (noInside (W126Triangle.detectsFour_sound p sub e))
  have no' : (((positive p c d b && positive p d a b && positive p a c b) ||
      (positive p d c b && positive p c a b && positive p a d b)) ||
      (positive p b d c && positive p d a c && positive p a b c) ||
      (positive p d b c && positive p b a c && positive p a d c)) = false := no
  have dcb := (cycle p b d c).trans (flip p b c d w)
  have bac := (cycle p b a c).symm.trans (flip p a b c x)
  simp only [cycle p b c d, (cycle p d a b).symm, flip p a b c x,
    dcb, (cycle p c a b).symm, flip p a b d y, flip p b c d w,
    (cycle p d a c).symm, (cycle p d b c).symm, bac, flip p a c d z] at no'
  exact fourBits _ _ _ _ (r.packet [a,b,c,d] four rfl) no'

#print axioms fourMiddle
end W140Convex
