import CrossNativeBinary

namespace PlaneTranslateCertificate.NativeBinary

/-- These two signed entries of native support 19 row 2815 give opposite
membership values to the same marked class, represented by (100,244). -/
theorem native19_row2815_impossible {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (A B : Plane) (a356 : I.member A 356) (a2164 : I.member A 2164)
    (b2145 : I.member B 2145) (equiv : I.member A 244 ↔ I.member B 395)
    (outside : ¬ I.member B 739) : ¬ (D 112 = 1708 ∧ D 1409 = 0) := by
  intro both
  obtain ⟨long,short⟩ := both
  have insideA := (line_membership_iff I D C E A 356 244 2164 112 1708 a356 long (by decide)).mpr a2164
  have insideB := equiv.mp insideA
  exact outside ((line_membership_iff I D C E B 2145 395 739 1409 0 b2145 short (by decide)).mp insideB)

end PlaneTranslateCertificate.NativeBinary

#print axioms PlaneTranslateCertificate.NativeBinary.native19_row2815_impossible
