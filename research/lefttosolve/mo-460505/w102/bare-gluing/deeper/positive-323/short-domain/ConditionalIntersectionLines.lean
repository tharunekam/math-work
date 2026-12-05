import TranslatedPlaneConflict

namespace PlaneTranslateCertificate

/-- Two translated planes separated by an incidence cannot share a noncollinear triple. -/
theorem line_of_separated_planes {Point Plane : Type} (I : Incidence Point Plane)
    (P Q : Plane) (s a b c p x y z : Point)
    [Decidable (I.collinear x y z)]
    (ha : I.member P a) (hb : I.member P b) (hc : I.member P c) (hp : I.member P p)
    (mx : I.translatePoint s a = x) (my : I.translatePoint s b = y)
    (mz : I.translatePoint s c = z)
    (qx : I.member Q x) (qy : I.member Q y) (qz : I.member Q z)
    (outside : ¬ I.member Q (I.translatePoint s p)) : I.collinear x y z := by
  cases (inferInstance : Decidable (I.collinear x y z)) with
  | isTrue h => exact h
  | isFalse hn =>
    have e : I.translatePlane s P = Q :=
      I.uniquePlane _ _ x y z (mx ▸ I.moveMember s P a ha)
        (my ▸ I.moveMember s P b hb) (mz ▸ I.moveMember s P c hc) qx qy qz hn
    exact False.elim (outside (e ▸ I.moveMember s P p hp))

def pairAxis (x y : Nat) : Nat :=
  let d := addDigits 7 x (addDigits 7 y y)
  min d (addDigits 7 d d)

def tripleSum (x y z : Nat) : Nat := addDigits 7 x (addDigits 7 y z)

/-- The original point labels, translation action and encoding of a signed line. -/
structure SignedEncoding {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat) : Prop where
  pointAction : ∀ t x, (I.translatePoint t x).val = addDigits 7 t.val x.val
  sums : ∀ x y z : Fin 2187, I.collinear x y z →
    D (pairAxis x.val y.val) = tripleSum x.val y.val z.val ∧
    D (pairAxis y.val z.val) = tripleSum x.val y.val z.val ∧
    D (pairAxis z.val x.val) = tripleSum x.val y.val z.val

private theorem moveLabel {Plane : Type} {I : Incidence (Fin 2187) Plane} {D : Nat → Nat}
    (E : SignedEncoding I D) (s x y : Fin 2187) (h : addDigits 7 s.val x.val = y.val) :
    I.translatePoint s x = y := Fin.ext ((E.pointAction s x).trans h)

/-- The five plane-99 incidences in both possible signed-1834 templates force a short axis. -/
theorem short1322_of_plane99 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (E : SignedEncoding I D) (P : Plane) [Decidable (I.collinear 2092 809 459)]
    (h0 : I.member P 0) (h459 : I.member P 459) (h809 : I.member P 809)
    (h2092 : I.member P 2092) (h1876 : ¬ I.member P 1876) : D 1322 = 0 := by
  have out : ¬ I.member P (I.translatePoint 1876 0) := by
    rw [moveLabel E 1876 0 1876 (by decide)]
    exact h1876
  have line := line_of_separated_planes I P P 1876 459 2092 809 0 2092 809 459
    h459 h2092 h809 h0 (moveLabel E 1876 459 2092 (by decide))
    (moveLabel E 1876 2092 809 (by decide)) (moveLabel E 1876 809 459 (by decide))
    h2092 h809 h459 out
  have h := (E.sums 2092 809 459 line).1
  have axis : pairAxis (2092 : Fin 2187).val (809 : Fin 2187).val = 1322 := by decide
  have sum : tripleSum (2092 : Fin 2187).val (809 : Fin 2187).val (459 : Fin 2187).val = 0 := by decide
  rw [axis, sum] at h
  exact h

/-- The separate planes 2722 and 2400 yield the next signed sum in the 44-pencil ledgers. -/
theorem sum850_of_planes2722_2400 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (E : SignedEncoding I D) (P Q : Plane) [Decidable (I.collinear 1781 1968 137)]
    (a0 : I.member P 0) (a271 : I.member P 271) (a1308 : I.member P 1308)
    (a137 : I.member P 137) (b1781 : I.member Q 1781) (b1968 : I.member Q 1968)
    (b137 : I.member Q 137) (b1834 : ¬ I.member Q 1834) :
    D 271 = 850 ∧ D 1121 = 850 ∧ D 1308 = 850 := by
  have out : ¬ I.member Q (I.translatePoint 1781 137) := by
    rw [moveLabel E 1781 137 1834 (by decide)]
    exact b1834
  have line := line_of_separated_planes I P Q 1781 0 271 1308 137 1781 1968 137
    a0 a271 a1308 a137 (moveLabel E 1781 0 1781 (by decide))
    (moveLabel E 1781 271 1968 (by decide)) (moveLabel E 1781 1308 137 (by decide))
    b1781 b1968 b137 out
  have h := E.sums 1781 1968 137 line
  have a : pairAxis (1781 : Fin 2187).val (1968 : Fin 2187).val = 271 := by decide
  have b : pairAxis (1968 : Fin 2187).val (137 : Fin 2187).val = 1121 := by decide
  have c : pairAxis (137 : Fin 2187).val (1781 : Fin 2187).val = 1308 := by decide
  have t : tripleSum (1781 : Fin 2187).val (1968 : Fin 2187).val (137 : Fin 2187).val = 850 := by decide
  rw [a, b, c, t] at h
  exact h

#print axioms line_of_separated_planes
#print axioms short1322_of_plane99
#print axioms sum850_of_planes2722_2400

end PlaneTranslateCertificate
