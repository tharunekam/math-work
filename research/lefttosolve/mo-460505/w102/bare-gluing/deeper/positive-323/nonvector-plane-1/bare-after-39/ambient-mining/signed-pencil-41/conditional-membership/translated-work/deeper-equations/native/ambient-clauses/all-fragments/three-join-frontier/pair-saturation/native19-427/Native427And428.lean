import Native19Row4225

namespace PlaneTranslateCertificate.JunctionFamily

/-- The native 427 and 428 exclusions use these same three signed families.
Five line closures suffice: the short line of axis 1447 certifies that the
three shared points 1832, 0, and 1535 in the second plane are noncollinear. -/
theorem native_427_428_three_family_obstruction {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (A B H : Plane)
    (a0 : I.member A 0) (a4 : I.member A 4) (a68 : I.member A 68)
    (a784 : I.member A 784) (a1833 : I.member A 1833)
    (b0 : I.member B 0) (b41 : I.member B 41) (b172 : I.member B 172)
    (b684 : ¬ I.member B 684)
    (h791 : I.member H 791) (h2145 : I.member H 2145)
    (transfer : I.member H 343 → I.member B 1832)
    (bare1456 : D 1456 = 650) (bare4 : D 4 = 734) :
    ¬ (D 112 = 1637 ∧ D 755 = 0 ∧ D 1447 = 0) := by
  rintro ⟨d112, d755, d1447⟩
  have a1536 := (NativeBinary.line_membership_iff I D C E A
    68 784 1536 755 0 a68 d755 (by decide)).mp a784
  have b1535 := (NativeBinary.line_membership_iff I D C E B
    41 172 1535 112 1637 b41 d112 (by decide)).mp b172
  have b735 : ¬ I.member B 735 := fun hin =>
    b684 ((NativeBinary.line_membership_iff I D C E B
      1535 684 735 1456 650 b1535 bare1456 (by decide)).mpr hin)
  have b8 : ¬ I.member B 8 := fun hin =>
    b735 ((NativeBinary.line_membership_iff I D C E B
      0 8 735 4 734 b0 bare4 (by decide)).mp hin)
  have b1832 := transfer ((NativeBinary.line_membership_iff I D C E H
    791 2145 343 1447 0 h791 d1447 (by decide)).mp h2145)
  have not_line : ¬ I.collinear 1832 0 1535 := by
    intro line
    have wrong := (E.sums 1832 0 1535 line).1
    have axis : pairAxis (1832 : Fin 2187).val (0 : Fin 2187).val = 1447 := by decide
    have total : tripleSum (1832 : Fin 2187).val (0 : Fin 2187).val
        (1535 : Fin 2187).val = 1069 := by decide
    rw [axis, total, d1447] at wrong
    exact Nat.noConfusion wrong
  have move (x y : Fin 2187) (h : addDigits 7 8 x.val = y.val) :
      I.translatePoint 8 x = y := Fin.ext ((E.pointAction 8 x).trans h)
  have m1833 := move 1833 1832 (by decide)
  have m4 := move 4 0 (by decide)
  have m1536 := move 1536 1535 (by decide)
  have same : I.translatePlane 8 A = B :=
    I.uniquePlane _ _ 1832 0 1535 (m1833 ▸ I.moveMember 8 A 1833 a1833)
      (m4 ▸ I.moveMember 8 A 4 a4) (m1536 ▸ I.moveMember 8 A 1536 a1536)
      b1832 b0 b1535 not_line
  have finalPoint := I.moveMember 8 A 0 a0
  rw [same, move 0 8 (by decide)] at finalPoint
  exact b8 finalPoint

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.native_427_428_three_family_obstruction
