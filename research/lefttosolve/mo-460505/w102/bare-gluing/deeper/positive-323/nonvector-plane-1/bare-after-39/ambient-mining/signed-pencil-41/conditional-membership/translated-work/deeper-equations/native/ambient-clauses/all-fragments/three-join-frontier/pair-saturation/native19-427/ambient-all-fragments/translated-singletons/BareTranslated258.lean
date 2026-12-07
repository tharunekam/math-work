import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

/-- Four source memberships, four target memberships and one exterior suffice.
No signed value is assumed before testing the proposed value at direction 258. -/
theorem bare258_ne_1954 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P Q : Plane)
    (p652 : I.member P 652) (p172 : I.member P 172)
    (p284 : I.member P 284) (p659 : I.member P 659)
    (q0 : I.member Q 0) (q743 : I.member Q 743)
    (q1095 : I.member Q 1095) (q16 : I.member Q 16)
    (out747 : ¬ I.member Q 747) : D 258 ≠ 1954 := by
  intro selected
  obtain ⟨signed743, signed1223⟩ :=
    orbit_sides I D C E 258 1705 258 1954 743 1223 selected (by decide)
  have p1628 : I.member P 1628 :=
    (NativeBinary.line_membership_iff I D C E P 652 172 1628 258 1954
      p652 selected (by decide)).mp p172
  have move (x y : Fin 2187) (hx : I.member P x)
      (h : addDigits 7 814 x.val = y.val) : I.member (I.translatePlane 814 P) y := by
    have eq : I.translatePoint 814 x = y := Fin.ext ((E.pointAction 814 x).trans h)
    exact eq ▸ I.moveMember 814 P x hx
  have independent : ¬ I.collinear 0 743 1095 := by
    intro line
    have value := (E.sums 0 743 1095 line).1
    have axis : pairAxis (0 : Fin 2187).val (743 : Fin 2187).val = 743 := by decide
    have total : tripleSum (0 : Fin 2187).val (743 : Fin 2187).val
        (1095 : Fin 2187).val = 1829 := by decide
    rw [axis, signed743, total] at value
    exact (by decide : (1954 : Nat) ≠ 1829) value
  have same : I.translatePlane 814 P = Q :=
    I.uniquePlane _ _ 0 743 1095 (move 1628 0 p1628 (by decide))
      (move 172 743 p172 (by decide)) (move 284 1095 p284 (by decide))
      q0 q743 q1095 independent
  have q1227 : I.member Q 1227 := same ▸ move 659 1227 p659 (by decide)
  exact out747 ((NativeBinary.line_membership_iff I D C E Q 16 1227 747 1223 1954
    q16 signed1223 (by decide)).mp q1227)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.bare258_ne_1954
