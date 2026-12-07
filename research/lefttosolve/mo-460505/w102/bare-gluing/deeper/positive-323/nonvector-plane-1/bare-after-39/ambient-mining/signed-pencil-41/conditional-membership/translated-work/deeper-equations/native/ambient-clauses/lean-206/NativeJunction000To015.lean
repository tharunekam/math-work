import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_000 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 246)
    (outside : ¬ I.member (P 1) 492) : ¬ (D 14 = 128 ∧ D 246 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 246 492 246 0 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_001 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 246)
    (outside : ¬ I.member (P 1) 604) : ¬ (D 14 = 128 ∧ D 246 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 246 604 246 121 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_002 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 246)
    (outside : ¬ I.member (P 1) 1867) : ¬ (D 14 = 128 ∧ D 246 = 2113) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 246 1867 246 2113 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_003 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (outside : ¬ I.member (P 1) 1845) : ¬ (D 14 = 128 ∧ D 253 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 14 1845 253 1617 h2677 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_004 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2388 : I.member (P 1) 201)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 246)
    (outside : ¬ I.member (P 1) 524) : ¬ (D 14 = 128 ∧ D 287 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 246 524 396 242 h2388 (orbit_sides I D C E 287 684 287 242 409 396 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_005 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 296)
    (outside : ¬ I.member (P 1) 2053) : ¬ (D 14 = 128 ∧ D 296 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 296 2053 296 1617 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_006 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 296)
    (outside : ¬ I.member (P 1) 1914) : ¬ (D 14 = 128 ∧ D 296 = 2174) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 296 1914 296 2174 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_007 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 246)
    (outside : ¬ I.member (P 1) 169) : ¬ (D 14 = 128 ∧ D 332 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 169 246 332 0 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_008 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 246)
    (outside : ¬ I.member (P 1) 1867) : ¬ (D 14 = 128 ∧ D 332 = 1707) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 246 1867 332 1707 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_009 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 246)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 14 = 128 ∧ D 332 = 2030) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 246 1944 332 2030 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_010 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 296)
    (outside : ¬ I.member (P 1) 1487) : ¬ (D 14 = 128 ∧ D 390 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 296 1487 390 1617 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_011 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 296)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 14 = 128 ∧ D 390 = 2077) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 296 1944 390 2077 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_012 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2388 : I.member (P 1) 201)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 246)
    (outside : ¬ I.member (P 1) 1579) : ¬ (D 14 = 128 ∧ D 396 = 1774) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 246 1579 396 1774 h2388 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_013 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (sameCell : I.member (P 1) 14 ↔ I.member (P 1) 296)
    (outside : ¬ I.member (P 1) 682) : ¬ (D 14 = 128 ∧ D 416 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 123 296 682 416 0 h2310 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_014 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 14 = 128 ∧ D 417 = 986) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 14 1378 417 986 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_015 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 14 = 128 ∧ D 417 = 1795) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 14 1944 417 1795 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_000
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_001
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_002
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_003
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_004
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_005
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_006
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_007
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_008
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_009
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_010
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_011
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_012
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_013
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_014
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_015
