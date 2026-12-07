import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

/-- Three marked joins forbid the two signed families carried by row 4225 of support 19. -/
theorem native19_row4225_impossible {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (A B : Plane)
    (a0 : I.member A 0) (a2019 : I.member A 2019) (a1758 : I.member A 1758)
    (b0 : I.member B 0) (insideBridge : I.member A 2153 ↔ I.member A 584)
    (outsideBridge : I.member A 748 ↔ I.member B 2019) (outside : ¬ I.member B 2153) :
    ¬ (D 112 = 1148 ∧ D 1040 = 135) := by
  intro signs
  have longA := (orbit_sides I D C E 112 1117 112 1148 1014 1117 signs.1 (by decide)).1
  have longB := (orbit_sides I D C E 1040 2050 1040 135 1094 1148 signs.2 (by decide)).1
  have step1 := NativeBinary.line_membership_iff I D C E A 0 2019 2153 1014 1148 a0 longA (by decide)
  have step2 := NativeBinary.line_membership_iff I D C E A 1758 584 748 1094 135 a1758 longB (by decide)
  have step3 := NativeBinary.line_membership_iff I D C E B 0 2019 2153 1014 1148 b0 longA (by decide)
  exact outside (step3.mp (outsideBridge.mp (step2.mp (insideBridge.mp (step1.mp a2019)))))

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.native19_row4225_impossible
