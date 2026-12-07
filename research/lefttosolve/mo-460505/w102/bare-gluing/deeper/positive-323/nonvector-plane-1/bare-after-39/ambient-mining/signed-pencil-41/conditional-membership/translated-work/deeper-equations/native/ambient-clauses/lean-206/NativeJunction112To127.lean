import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_112 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 117) : ¬ (D 368 = 1290 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 117 929 368 1290 h2677 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_113 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1986) : ¬ (D 368 = 1617 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 929 1986 1046 1617 h4051 (orbit_sides I D C E 368 1981 368 1617 1303 1046 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_114 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 929 ↔ I.member (P 1) 209)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 369 = 1181 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 209 1378 369 1181 h2756 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_115 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 929 ↔ I.member (P 1) 209)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 369 = 1747 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 209 1944 369 1747 h2756 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_116 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1916)
    (outside : ¬ I.member (P 1) 682) : ¬ (D 386 = 1617 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 682 1916 386 1617 h2190 signedA (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_117 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 773 ↔ I.member (P 1) 193)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 386 = 2057 ∧ D 1012 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 773 1862 1012 89 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 193 243 1245 2057 h4051 (orbit_sides I D C E 386 1761 386 2057 812 1245 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_118 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 929 ↔ I.member (P 1) 209)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 388 = 2070 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 209 243 1261 2070 h4051 (orbit_sides I D C E 388 1766 388 2070 812 1261 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_119 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1224) : ¬ (D 409 = 1617 ∧ D 1224 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 569 1777 409 1617 h2190 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1224 1777 1224 58 h2187 signedB (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_120 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1336) : ¬ (D 409 = 1617 ∧ D 1259 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 569 1777 409 1617 h2190 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1336 1777 1336 89 h2187 (orbit_sides I D C E 1259 1854 1259 89 1336 1413 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_121 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 1624 ↔ I.member (P 1) 638)
    (outside : ¬ I.member (P 1) 483) : ¬ (D 409 = 1950 ∧ D 425 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 569 1624 409 1950 h2190 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 483 638 480 35 h2190 (orbit_sides I D C E 425 609 425 35 457 480 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_122 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 1624 ↔ I.member (P 1) 1630)
    (outside : ¬ I.member (P 1) 882) : ¬ (D 409 = 1950 ∧ D 833 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 569 1624 409 1950 h2190 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 882 1630 888 58 h2190 (orbit_sides I D C E 833 1685 833 58 888 856 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_123 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2677 : I.member (P 1) 490)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1134) : ¬ (D 409 = 1950 ∧ D 1219 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 569 1624 409 1950 h2190 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1134 1624 1385 89 h2677 (orbit_sides I D C E 1219 1786 1219 89 1296 1385 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_124 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 1624 ↔ I.member (P 1) 1630)
    (outside : ¬ I.member (P 1) 1079) : ¬ (D 409 = 1950 ∧ D 1239 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 569 1624 409 1950 h2190 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 1079 1630 1239 89 h2756 signedB (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_125 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 773 ↔ I.member (P 1) 193)
    (outside : ¬ I.member (P 1) 535) : ¬ (D 414 = 1617 ∧ D 1012 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 773 1862 1012 89 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 193 535 1245 1617 h4051 (orbit_sides I D C E 414 2175 414 1617 1245 1101 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_126 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 903 ↔ I.member (P 1) 417)
    (outside : ¬ I.member (P 1) 1242) : ¬ (D 417 = 930 ∧ D 795 = 135) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 417 1242 417 930 h2187 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_127 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 903 ↔ I.member (P 1) 417)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 431 = 1389 ∧ D 795 = 135) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 417 1378 431 1389 h2756 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_112
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_113
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_114
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_115
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_116
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_117
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_118
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_119
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_120
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_121
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_122
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_123
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_124
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_125
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_126
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_127
