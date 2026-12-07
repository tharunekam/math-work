import ConditionalIntersectionLines

namespace PlaneTranslateCertificate

/-- Four simultaneous incidence facts identify two planes whenever the two
candidate third points give different encoded ternary sums for a fixed pair. -/
theorem planes_equal_of_four_signed_points {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat) (E : SignedEncoding I D)
    (P Q : Plane) (a b c d : Fin 2187)
    (pa : I.member P a) (pb : I.member P b) (pc : I.member P c) (pd : I.member P d)
    (qa : I.member Q a) (qb : I.member Q b) (qc : I.member Q c) (qd : I.member Q d)
    (different : tripleSum a.val b.val c.val ≠ tripleSum a.val b.val d.val) : P = Q := by
  by_cases third : D (pairAxis a.val b.val) = tripleSum a.val b.val c.val
  · apply I.uniquePlane P Q a b d pa pb pd qa qb qd
    intro collinear
    exact different (third.symm.trans (E.sums a b d collinear).1)
  · apply I.uniquePlane P Q a b c pa pb pc qa qb qc
    intro collinear
    exact third (E.sums a b c collinear).1

/-- Equality of the planes transports every incidence, including exteriors
by contraposition, without having to assume a signed value on any shared pair. -/
theorem transfer_of_four_translated_signed_points {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat) (E : SignedEncoding I D)
    (P Q : Plane) (s a b c d u v w z p q : Fin 2187)
    (pa : I.member P a) (pb : I.member P b) (pc : I.member P c) (pd : I.member P d)
    (qu : I.member Q u) (qv : I.member Q v) (qw : I.member Q w) (qz : I.member Q z)
    (mapA : I.translatePoint s a = u) (mapB : I.translatePoint s b = v)
    (mapC : I.translatePoint s c = w) (mapD : I.translatePoint s d = z)
    (mapP : I.translatePoint s p = q)
    (different : tripleSum u.val v.val w.val ≠ tripleSum u.val v.val z.val) :
    I.member P p → I.member Q q := by
  have left {x y : Fin 2187} (move : I.translatePoint s x = y) (inside : I.member P x) :
      I.member (I.translatePlane s P) y := move ▸ I.moveMember s P x inside
  have same := planes_equal_of_four_signed_points I D E (I.translatePlane s P) Q u v w z
    (left mapA pa) (left mapB pb) (left mapC pc) (left mapD pd) qu qv qw qz different
  intro inside
  exact same ▸ left mapP inside

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.planes_equal_of_four_signed_points
#print axioms PlaneTranslateCertificate.transfer_of_four_translated_signed_points
