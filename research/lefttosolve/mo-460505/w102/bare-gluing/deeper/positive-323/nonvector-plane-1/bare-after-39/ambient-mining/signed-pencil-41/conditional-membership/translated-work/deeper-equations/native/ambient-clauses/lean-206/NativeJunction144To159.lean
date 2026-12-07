import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_144 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 1303 ↔ I.member (P 1) 583)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 450 = 1828 ∧ D 1288 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1303 1862 1288 0 h2310 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 484 583 812 1828 h4049 (orbit_sides I D C E 450 1621 450 1828 1019 812 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_145 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1653)
    (outside : ¬ I.member (P 1) 545) : ¬ (D 452 = 808 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 545 1653 1149 808 h4049 (orbit_sides I D C E 452 1331 452 808 1149 1331 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_146 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1653)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 452 = 1440 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 484 1653 812 1440 h4049 (orbit_sides I D C E 452 1018 452 1440 812 1018 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_147 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1827)
    (outside : ¬ I.member (P 1) 452) : ¬ (D 452 = 2009 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 452 1827 452 2009 h2187 signedA (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_148 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1827)
    (outside : ¬ I.member (P 1) 452) : ¬ (D 462 = 1412 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 452 1827 1031 1412 h3885 (orbit_sides I D C E 462 1031 462 1412 812 1031 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_149 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 364) : ¬ (D 477 = 808 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 364 929 477 808 h2677 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_150 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 1709)
    (outside : ¬ I.member (P 1) 729) : ¬ (D 477 = 1617 ∧ D 980 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 729 1709 980 0 h2677 signedB (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_151 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 582)
    (outside : ¬ I.member (P 1) 915) : ¬ (D 477 = 1617 ∧ D 985 = 166) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 582 915 1151 166 h4051 (orbit_sides I D C E 985 2124 985 166 1151 1062 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_152 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 2112)
    (outside : ¬ I.member (P 1) 1053) : ¬ (D 477 = 1617 ∧ D 1059 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 1053 2112 1059 0 h2190 signedB (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_153 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 1709)
    (outside : ¬ I.member (P 1) 1219) : ¬ (D 477 = 1617 ∧ D 1219 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1219 1709 1219 0 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_154 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 1709)
    (outside : ¬ I.member (P 1) 1242) : ¬ (D 477 = 1617 ∧ D 1219 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1242 1709 1242 35 h2187 (orbit_sides I D C E 1219 1732 1219 35 1242 1277 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_155 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 1709)
    (outside : ¬ I.member (P 1) 1296) : ¬ (D 477 = 1617 ∧ D 1219 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1296 1709 1296 89 h2187 (orbit_sides I D C E 1219 1786 1219 89 1296 1385 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_156 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 1709)
    (outside : ¬ I.member (P 1) 1216) : ¬ (D 477 = 1617 ∧ D 1222 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 1216 1709 1222 0 h2190 signedB (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_157 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 1839)
    (outside : ¬ I.member (P 1) 1425) : ¬ (D 477 = 1617 ∧ D 1224 = 189) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 1425 1839 1224 189 h2388 signedB (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_158 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 406) : ¬ (D 771 = 89 ∧ D 1339 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1091 1698 1339 0 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 406 1091 851 89 h4049 (orbit_sides I D C E 771 1613 771 89 851 928 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_159 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 772 = 89 ∧ D 812 = 603) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 929 812 603 h4051 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_144
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_145
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_146
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_147
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_148
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_149
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_150
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_151
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_152
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_153
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_154
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_155
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_156
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_157
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_158
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_159
