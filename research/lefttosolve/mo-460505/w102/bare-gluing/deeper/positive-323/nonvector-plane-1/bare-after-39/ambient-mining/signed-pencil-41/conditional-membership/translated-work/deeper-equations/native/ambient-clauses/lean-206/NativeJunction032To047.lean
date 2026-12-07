import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_032 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 530) : ¬ (D 112 = 25 ∧ D 410 = 1499) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 199 530 1373 1499 h4049 (orbit_sides I D C E 410 2061 410 1499 1373 1206 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_033 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 973) : ¬ (D 112 = 25 ∧ D 447 = 930) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 199 973 447 930 h2677 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_034 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 1302)
    (outside : ¬ I.member (P 1) 1785) : ¬ (D 112 = 25 ∧ D 447 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 1302 1785 1125 1617 h3885 (orbit_sides I D C E 447 2142 447 1617 1221 1125 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_035 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 1218) : ¬ (D 112 = 25 ∧ D 1373 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 199 1218 1373 0 h4049 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_036 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 997) : ¬ (D 112 = 875 ∧ D 1218 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 490 1209 1339 121 h3885 (orbit_sides I D C E 1218 1819 1218 121 1339 1451 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 997 1209 903 875 h4051 (orbit_sides I D C E 112 772 112 875 903 772 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_037 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 826) : ¬ (D 112 = 903 ∧ D 1046 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 490 929 1056 121 h4051 (orbit_sides I D C E 1046 2102 1046 121 1056 1177 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 826 929 875 903 h3885 (orbit_sides I D C E 112 875 112 903 772 875 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_038 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 413 ↔ I.member (P 1) 1980)
    (outside : ¬ I.member (P 1) 2092) : ¬ (D 112 = 1162 ∧ D 332 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 413 1698 332 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1980 2092 1059 1162 h2310 (orbit_sides I D C E 112 1059 112 1162 1031 1059 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_039 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 1624 ↔ I.member (P 1) 1630)
    (outside : ¬ I.member (P 1) 1499) : ¬ (D 112 = 1265 ∧ D 409 = 1950) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 569 1624 409 1950 h2190 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 1499 1630 1374 1265 h2756 (orbit_sides I D C E 112 1396 112 1265 1374 1396 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_040 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1808) : ¬ (D 112 = 1359 ∧ D 409 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 569 1777 409 1617 h2190 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1777 1808 1259 1359 h2187 (orbit_sides I D C E 112 1259 112 1359 1390 1259 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_041 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1487) : ¬ (D 112 = 1428 ∧ D 266 = 808) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 123 1750 1288 1428 h4049 (orbit_sides I D C E 112 1319 112 1428 1288 1319 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1487 1750 1274 808 h2677 (orbit_sides I D C E 266 1274 266 808 1035 1274 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_042 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2388 : I.member (P 1) 201)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 668) : ¬ (D 112 = 1428 ∧ D 292 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 123 1750 1288 1428 h4049 (orbit_sides I D C E 112 1319 112 1428 1288 1319 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 668 1750 292 1617 h2388 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_043 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 596) : ¬ (D 112 = 1428 ∧ D 463 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 123 1750 1288 1428 h4049 (orbit_sides I D C E 112 1319 112 1428 1288 1319 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 596 1750 463 1617 h2190 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_044 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1320) : ¬ (D 112 = 1428 ∧ D 1280 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 123 1750 1288 1428 h4049 (orbit_sides I D C E 112 1319 112 1428 1288 1319 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 1320 1750 1317 121 h2190 (orbit_sides I D C E 1280 1841 1280 121 1317 1411 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_045 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 112 ↔ I.member (P 1) 585)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 112 = 1477 ∧ D 342 = 1720) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 112 1698 112 1477 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 585 812 1720 h4051 (orbit_sides I D C E 342 1621 342 1720 1154 812 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_046 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 112 ↔ I.member (P 1) 585)
    (outside : ¬ I.member (P 1) 1761) : ¬ (D 112 = 1477 ∧ D 414 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 112 1698 112 1477 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 585 1761 414 1617 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_047 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 112 ↔ I.member (P 1) 99)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 112 = 1477 ∧ D 414 = 1963) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 112 1698 112 1477 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 99 243 1397 1963 h4051 (orbit_sides I D C E 414 1792 414 1963 812 1397 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_032
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_033
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_034
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_035
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_036
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_037
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_038
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_039
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_040
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_041
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_042
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_043
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_044
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_045
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_046
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_047
