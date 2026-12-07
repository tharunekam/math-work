import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_064 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 622)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 112 = 1989 ∧ D 417 = 1795) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1862 112 1989 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 484 622 812 1795 h4049 (orbit_sides I D C E 417 1621 417 1795 986 812 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_065 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 622)
    (outside : ¬ I.member (P 1) 915) : ¬ (D 112 = 1989 ∧ D 985 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1862 112 1989 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 622 915 1188 242 h4051 (orbit_sides I D C E 985 2173 985 242 1188 1106 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_066 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 997) : ¬ (D 112 = 1989 ∧ D 1227 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1862 112 1989 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 702 997 1227 121 h3885 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_067 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 622)
    (outside : ¬ I.member (P 1) 1040) : ¬ (D 112 = 1989 ∧ D 1390 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1862 112 1989 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 622 1040 1390 0 h3885 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_068 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 725)
    (outside : ¬ I.member (P 1) 479) : ¬ (D 112 = 2084 ∧ D 246 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1864 112 2084 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 479 725 479 121 h2187 (orbit_sides I D C E 246 604 246 121 367 479 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_069 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 725)
    (outside : ¬ I.member (P 1) 287) : ¬ (D 112 = 2084 ∧ D 316 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1864 112 2084 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 287 725 329 121 h2388 (orbit_sides I D C E 316 642 316 121 329 447 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_070 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1487) : ¬ (D 112 = 2084 ∧ D 375 = 808) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1864 112 2084 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 702 1487 1066 808 h4049 (orbit_sides I D C E 375 1405 375 808 1066 1405 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_071 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 622)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 112 = 2084 ∧ D 379 = 1757) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1864 112 2084 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 622 812 1757 h4051 (orbit_sides I D C E 379 1621 379 1757 1188 812 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_072 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 622)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 112 = 2084 ∧ D 417 = 1795) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1864 112 2084 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 484 622 812 1795 h4049 (orbit_sides I D C E 417 1621 417 1795 986 812 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_073 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 622)
    (outside : ¬ I.member (P 1) 915) : ¬ (D 112 = 2084 ∧ D 985 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1864 112 2084 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 622 915 1188 242 h4051 (orbit_sides I D C E 985 2173 985 242 1188 1106 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_074 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 997) : ¬ (D 112 = 2084 ∧ D 1227 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1864 112 2084 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 702 997 1227 121 h3885 signedB (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_075 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 702 ↔ I.member (P 1) 622)
    (outside : ¬ I.member (P 1) 1040) : ¬ (D 112 = 2084 ∧ D 1390 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 702 1864 112 2084 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 622 1040 1390 0 h3885 signedB (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_076 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 997) : ¬ (D 112 = 2173 ∧ D 1218 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 490 1209 1339 121 h3885 (orbit_sides I D C E 1218 1819 1218 121 1339 1451 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 997 1209 994 2173 h2190 (orbit_sides I D C E 112 2061 112 2173 994 1206 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_077 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 648) : ¬ (D 247 = 89 ∧ D 332 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 413 1698 332 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 413 648 413 89 h2187 (orbit_sides I D C E 247 571 247 89 324 413 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_078 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1463) : ¬ (D 247 = 89 ∧ D 443 = 1818) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 2111 443 1818 h2388 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 1463 2111 413 89 h4051 (orbit_sides I D C E 247 571 247 89 324 413 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_079 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 494) : ¬ (D 247 = 166 ∧ D 332 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 413 1698 332 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 413 494 413 166 h2187 (orbit_sides I D C E 247 648 247 166 413 324 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_064
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_065
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_066
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_067
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_068
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_069
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_070
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_071
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_072
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_073
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_074
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_075
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_076
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_077
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_078
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_079
