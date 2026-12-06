import Primary1660SignedObstruction

namespace W102.Point21
open PlaneTranslateCertificate

/-- Two alternatives of the first complete signed pencil force canonical point 21 into the marked plane. -/
theorem member21_of_pencil41 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (h0 : I.member P 0) (h243 : I.member P 243) (h322 : I.member P 322)
    (h1781 : I.member P 1781) (h2022 : I.member P 2022)
    (s10 : D 10 = 92) (s15 : D 15 = 255) (s261 : D 261 = 255) (s1425 : D 1425 = 1842)
    (choice : D 41 = 1491 ∨ D 41 = 1731) : I.member P 21 := by
  have h2015 : I.member P 2015 := by
    rcases choice with a | b
    · have h1766 : I.member P 1766 :=
        member_of_signed_pair I D C P 322 243 1766 41 1491 (by decide)
          h322 h243 (by decide) a (by decide)
      exact member_of_signed_pair I D C P 1766 1781 2015 15 255 (by decide)
        h1766 h1781 (by decide) s15 (by decide)
    · exact member_of_signed_pair I D C P 322 243 2015 41 1731 (by decide)
        h322 h243 (by decide) b (by decide)
  have h2094 : I.member P 2094 :=
    member_of_signed_pair I D C P 2015 2022 2094 10 92 (by decide)
      h2015 h2022 (by decide) s10 (by decide)
  have h261 : I.member P 261 :=
    member_of_signed_pair I D C P 2094 243 261 1425 1842 (by decide)
      h2094 h243 (by decide) s1425 (by decide)
  exact member_of_signed_pair I D C P 261 0 21 261 255 (by decide)
    h261 h0 (by decide) s261 (by decide)

end W102.Point21

#print axioms W102.Point21.member21_of_pencil41
