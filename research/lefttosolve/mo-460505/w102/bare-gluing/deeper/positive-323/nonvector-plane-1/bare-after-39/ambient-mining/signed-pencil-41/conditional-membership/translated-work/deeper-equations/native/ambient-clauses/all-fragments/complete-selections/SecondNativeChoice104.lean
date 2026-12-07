import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

/-- These two choices in the native tables on marks 19 and 21 identify a
known positive class with a known exterior class in the second fragment. -/
theorem next_native_choice_104_forbidden {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (A : Plane)
    (a0 : I.member A 0) (a3 : I.member A 3) (a123 : I.member A 123)
    (joined : I.member A 14 ↔ I.member A 296) (outside : ¬ I.member A 566) :
    ¬ (D 14 = 128 ∧ D 270 = 16) := by
  intro signs
  have innerLine := NativeBinary.line_membership_iff I D C E A 0 14 123 14 128 a0 signs.1 (by decide)
  have labelled := (orbit_sides I D C E 270 556 270 16 286 293 signs.2 (by decide)).2
  have outerLine := NativeBinary.line_membership_iff I D C E A 3 296 566 293 16 a3 labelled (by decide)
  exact outside (outerLine.mp (joined.mp (innerLine.mpr a123)))

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.next_native_choice_104_forbidden
