import Init

namespace PlaneTranslateCertificate

/-- The incidence properties needed to replay a translated-plane conflict. -/
structure Incidence (Point Plane : Type) where
  member : Plane → Point → Prop
  collinear : Point → Point → Point → Prop
  translatePoint : Point → Point → Point
  translatePlane : Point → Plane → Plane
  moveMember : ∀ t P x, member P x → member (translatePlane t P) (translatePoint t x)
  moveLine : ∀ t x y z, collinear x y z →
    collinear (translatePoint t x) (translatePoint t y) (translatePoint t z)
  lineClosed : ∀ P x y z, x ≠ y → member P x → member P y → collinear x y z → member P z
  uniquePlane : ∀ P Q x y z, member P x → member P y → member P z →
    member Q x → member Q y → member Q z → (¬ collinear x y z) → P = Q

/-- Positive and exterior incidences in three planes contradict a common triple.
The three points in the second plane are given in its own coordinates. -/
theorem translated_conflict {Point Plane : Type} (I : Incidence Point Plane)
    (A B C : Plane) (s t a b c p x y z : Point)
    (ha : I.member A a) (hb : I.member A b) (hc : I.member A c) (hp : I.member A p)
    (hx : I.translatePoint s a = x) (hy : I.translatePoint s b = y)
    (hz : I.translatePoint s c = z)
    (bx : I.member B x) (by_ : I.member B y) (bz : I.member B z)
    (bp : ¬ I.member B (I.translatePoint s p))
    (ne : I.translatePoint t x ≠ I.translatePoint t y)
    (cx : I.member C (I.translatePoint t x)) (cy : I.member C (I.translatePoint t y))
    (cz : ¬ I.member C (I.translatePoint t z)) : False := by
  have triangle : ¬ I.collinear x y z := fun h =>
    cz (I.lineClosed C _ _ _ ne cx cy (I.moveLine t x y z h))
  have align : I.translatePlane s A = B :=
    I.uniquePlane _ _ x y z (hx ▸ I.moveMember s A a ha)
      (hy ▸ I.moveMember s A b hb) (hz ▸ I.moveMember s A c hc) bx by_ bz triangle
  exact bp (align ▸ I.moveMember s A p hp)

/-- Point labels are the base-three numerals of seven coordinates, low coordinate first. -/
def addDigits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => (a%3+b%3)%3+3*addDigits n (a/3) (b/3)

/-- Coordinate-level replay of the fixed D(1297)=1996 obstruction in specimen 323.
The eleven membership hypotheses are the independently reconstructed ledger entries. -/
theorem specimen323_signed1996 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (pointAction : ∀ s x, (I.translatePoint s x).val = addDigits 7 s.val x.val) (p1992 p5 p4 : Plane)
    (a672 : I.member p1992 672) (a1274 : I.member p1992 1274)
    (a355 : I.member p1992 355) (a0 : I.member p1992 0)
    (b395 : I.member p5 395) (b1183 : I.member p5 1183)
    (b21 : I.member p5 21) (b722 : ¬ I.member p5 722)
    (c741 : I.member p4 741) (c1613 : I.member p4 1613)
    (c1423 : ¬ I.member p4 1423) : False := by
  have move (s x y : Fin 2187) (h : addDigits 7 s.val x.val = y.val) :
      I.translatePoint s x = y := Fin.ext ((pointAction s x).trans h)
  have hp := move 722 0 722 (by decide)
  have hx := move 1411 395 741 (by decide)
  have hy := move 1411 1183 1613 (by decide)
  have hz := move 1411 21 1423 (by decide)
  apply translated_conflict I p1992 p5 p4 722 1411 672 1274 355 0 395 1183 21
      a672 a1274 a355 a0
      (move 722 672 395 (by decide)) (move 722 1274 1183 (by decide))
      (move 722 355 21 (by decide)) b395 b1183 b21
  · rw [hp]
    exact b722
  · rw [hx, hy]
    decide
  · rw [hx]
    exact c741
  · rw [hy]
    exact c1613
  · rw [hz]
    exact c1423

#print axioms translated_conflict
#print axioms specimen323_signed1996

end PlaneTranslateCertificate
