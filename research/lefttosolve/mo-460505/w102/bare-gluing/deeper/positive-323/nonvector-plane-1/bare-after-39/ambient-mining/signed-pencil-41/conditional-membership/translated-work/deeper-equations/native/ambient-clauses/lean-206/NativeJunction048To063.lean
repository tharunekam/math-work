import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_048 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 112 ↔ I.member (P 1) 20)
    (outside : ¬ I.member (P 1) 1763) : ¬ (D 112 = 1477 ∧ D 423 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 112 1698 112 1477 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 20 1763 423 1617 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_049 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 112 ↔ I.member (P 1) 20)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 112 = 1477 ∧ D 423 = 1801) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 112 1698 112 1477 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 20 1944 423 1801 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_050 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 112 ↔ I.member (P 1) 585)
    (outside : ¬ I.member (P 1) 952) : ¬ (D 112 = 1477 ∧ D 1002 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 112 1698 112 1477 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 585 952 1154 242 h4051 (orbit_sides I D C E 1002 2156 1002 242 1154 1123 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_051 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 1839)
    (outside : ¬ I.member (P 1) 92) : ¬ (D 112 = 1808 ∧ D 477 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 92 1839 112 1808 h2388 signedA (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_052 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 112 = 1848 ∧ D 285 = 2182) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 199 484 1373 2182 h4049 (orbit_sides I D C E 285 1906 285 2182 812 1373 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_053 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 407) : ¬ (D 112 = 1848 ∧ D 316 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 199 407 447 121 h2677 (orbit_sides I D C E 316 642 316 121 329 447 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_054 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 112 = 1848 ∧ D 371 = 2090) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 226 243 1278 2090 h4051 (orbit_sides I D C E 371 1746 371 2090 812 1278 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_055 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 112 = 1848 ∧ D 389 = 1198) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 226 1378 389 1198 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_056 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 112 = 1848 ∧ D 389 = 1764) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 226 1944 389 1764 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_057 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 530) : ¬ (D 112 = 1848 ∧ D 410 = 1499) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 199 530 1373 1499 h4049 (orbit_sides I D C E 410 2061 410 1499 1373 1206 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_058 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 973) : ¬ (D 112 = 1848 ∧ D 447 = 930) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 199 973 447 930 h2677 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_059 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 1302)
    (outside : ¬ I.member (P 1) 1785) : ¬ (D 112 = 1848 ∧ D 447 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 1302 1785 1125 1617 h3885 (orbit_sides I D C E 447 2142 447 1617 1221 1125 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_060 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 1218) : ¬ (D 112 = 1848 ∧ D 1373 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 226 1862 112 1848 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 199 1218 1373 0 h4049 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_061 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 725)
    (outside : ¬ I.member (P 1) 479) : ¬ (D 112 = 1989 ∧ D 246 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1862 112 1989 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 479 725 479 121 h2187 (orbit_sides I D C E 246 604 246 121 367 479 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_062 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 725)
    (outside : ¬ I.member (P 1) 287) : ¬ (D 112 = 1989 ∧ D 316 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1862 112 1989 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 287 725 329 121 h2388 (orbit_sides I D C E 316 642 316 121 329 447 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_063 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 622)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 112 = 1989 ∧ D 379 = 1757) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1862 112 1989 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 622 812 1757 h4051 (orbit_sides I D C E 379 1621 379 1757 1188 812 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_048
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_049
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_050
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_051
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_052
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_053
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_054
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_055
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_056
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_057
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_058
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_059
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_060
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_061
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_062
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_063
