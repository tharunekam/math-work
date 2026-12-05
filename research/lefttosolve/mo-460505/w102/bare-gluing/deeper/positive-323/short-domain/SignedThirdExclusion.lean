import ConditionalIntersectionLines

namespace PlaneTranslateCertificate

/-- The sum and two known labels determine the third point of a ternary signed line. -/
def thirdLabel (total x y : Nat) : Nat :=
  addDigits 7 total (addDigits 7 (addDigits 7 x x) (addDigits 7 y y))

/-- The original-coordinate signed table supplies the third point of each pair. -/
structure SignedPairCompletion {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) : Prop where
  through : ∀ x y : Fin 2187, x ≠ y →
    ∃ z : Fin 2187, I.collinear x y z ∧
      z.val = thirdLabel (D (pairAxis x.val y.val)) x.val y.val

/-- A closed plane with two prescribed members and an exterior third excludes
the signed cell that would complete those two members at the exterior point. -/
theorem excluded_signed_third {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (distinct : x ≠ y)
    (insideX : I.member P x) (insideY : I.member P y) (outsideZ : ¬ I.member P z)
    (axis : pairAxis x.val y.val = d) (sum : thirdLabel t x.val y.val = z.val) :
    D d ≠ t := by
  intro h
  obtain ⟨w, col, encoded⟩ := C.through x y distinct
  rw [axis, h] at encoded
  have same : w = z := Fin.ext (encoded.trans sum)
  exact outsideZ (same ▸ I.lineClosed P x y w distinct insideX insideY col)

/-- The three physical flags for fragment 120 rule out short direction 1223.
This removes four of the six initially compatible marked-1834 host tables. -/
theorem specimen323_nonshort1223 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (h265 : I.member P 265) (h747 : I.member P 747) (h1970 : ¬ I.member P 1970) :
    D 1223 ≠ 0 := by
  exact excluded_signed_third I D C P 265 747 1970 1223 0
    (by decide) h265 h747 h1970 (by decide) (by decide)

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.excluded_signed_third
#print axioms PlaneTranslateCertificate.specimen323_nonshort1223
