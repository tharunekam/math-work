import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_128 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 903 ↔ I.member (P 1) 417)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 431 = 1958 ∧ D 795 = 135) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 417 1944 431 1958 h2756 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_129 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1653)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 438 = 1007 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 1653 1944 1436 1007 h2756 (orbit_sides I D C E 438 812 438 1007 1436 812 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_130 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 400 ↔ I.member (P 1) 1840)
    (outside : ¬ I.member (P 1) 1427) : ¬ (D 441 = 1499 ∧ D 1226 = 189) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 400 1698 441 1499 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 1427 1840 1226 189 h2388 signedB (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_131 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 400 ↔ I.member (P 1) 1840)
    (outside : ¬ I.member (P 1) 1293) : ¬ (D 441 = 1499 ∧ D 1312 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 400 1698 441 1499 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 1293 1840 1335 58 h2388 (orbit_sides I D C E 1312 1941 1312 58 1361 1335 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_132 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 328) : ¬ (D 443 = 808 ∧ D 773 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 1089 443 808 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 328 1089 773 0 h4049 signedB (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_133 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 405) : ¬ (D 443 = 808 ∧ D 773 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 1089 443 808 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 405 1089 850 89 h4049 (orbit_sides I D C E 773 1611 773 89 850 927 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_134 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (outside : ¬ I.member (P 1) 2024) : ¬ (D 443 = 808 ∧ D 1012 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 1089 443 808 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1089 2024 1089 89 h2187 (orbit_sides I D C E 1012 2101 1012 89 1089 1178 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_135 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 368) : ¬ (D 443 = 1009 ∧ D 1051 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 1299 443 1009 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 368 1299 1208 89 h3885 (orbit_sides I D C E 1051 2062 1051 89 1128 1208 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_136 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (outside : ¬ I.member (P 1) 1761) : ¬ (D 443 = 1009 ∧ D 1245 = 135) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 1299 443 1009 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1299 1761 1299 135 h2187 (orbit_sides I D C E 1245 1815 1245 135 1299 1434 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_137 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (outside : ¬ I.member (P 1) 1869) : ¬ (D 443 = 1009 ∧ D 1299 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 1299 443 1009 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1299 1869 1299 0 h2187 signedB (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_138 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (sameCell : I.member (P 1) 770 ↔ I.member (P 1) 2180)
    (outside : ¬ I.member (P 1) 1418) : ¬ (D 443 = 1449 ∧ D 771 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 770 443 1449 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1418 2180 928 89 h2677 (orbit_sides I D C E 771 1613 771 89 851 928 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_139 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1808) : ¬ (D 443 = 1449 ∧ D 984 = 189) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 770 443 1449 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 770 1808 1173 189 h2756 (orbit_sides I D C E 984 2157 984 189 1173 1119 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_140 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (sameCell : I.member (P 1) 770 ↔ I.member (P 1) 2180)
    (outside : ¬ I.member (P 1) 1053) : ¬ (D 443 = 1449 ∧ D 1047 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 770 443 1449 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1053 2180 1047 89 h2310 signedB (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_141 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1885) : ¬ (D 443 = 1449 ∧ D 1150 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 770 443 1449 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 770 1885 1173 35 h2756 (orbit_sides I D C E 1150 2071 1150 35 1173 1199 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_142 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1943) : ¬ (D 443 = 1449 ∧ D 1173 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 770 443 1449 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 770 1943 1173 0 h2756 signedB (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_143 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (outside : ¬ I.member (P 1) 1379) : ¬ (D 443 = 1499 ∧ D 1385 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 1789 443 1499 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 1379 1789 1385 0 h2190 signedB (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_128
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_129
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_130
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_131
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_132
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_133
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_134
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_135
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_136
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_137
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_138
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_139
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_140
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_141
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_142
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_143
