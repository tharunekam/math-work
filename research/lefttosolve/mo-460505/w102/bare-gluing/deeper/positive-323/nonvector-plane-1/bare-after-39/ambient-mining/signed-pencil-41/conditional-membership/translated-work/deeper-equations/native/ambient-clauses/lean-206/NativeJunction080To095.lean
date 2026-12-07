import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_080 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1540) : ¬ (D 247 = 166 ∧ D 443 = 1818) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 2111 443 1818 h2388 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 1540 2111 324 166 h4051 (orbit_sides I D C E 247 648 247 166 413 324 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_081 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 247 = 930 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 243 929 247 930 h2677 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_082 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1173) : ¬ (D 247 = 1617 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 929 1173 1177 1617 h2677 (orbit_sides I D C E 247 2102 247 1617 1415 1177 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_083 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1827)
    (outside : ¬ I.member (P 1) 1579) : ¬ (D 260 = 1069 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 1579 1827 812 1069 h2388 (orbit_sides I D C E 260 812 260 1069 1317 812 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_084 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1827)
    (outside : ¬ I.member (P 1) 452) : ¬ (D 260 = 2129 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 452 1827 260 2129 h2388 signedA (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_085 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 1352 ↔ I.member (P 1) 338)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 267 = 1310 ∧ D 1239 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1352 1862 1265 58 h2310 (orbit_sides I D C E 1239 1771 1239 58 1288 1265 signedB (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 338 1378 267 1310 h2756 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_086 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 1352 ↔ I.member (P 1) 338)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 267 = 2119 ∧ D 1239 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1352 1862 1265 58 h2310 (orbit_sides I D C E 1239 1771 1239 58 1288 1265 signedB (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 338 1944 267 2119 h2756 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_087 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 1303 ↔ I.member (P 1) 583)
    (outside : ¬ I.member (P 1) 395) : ¬ (D 272 = 0 ∧ D 1288 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1303 1862 1288 0 h2310 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 123 395 583 272 0 h2310 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_088 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 1303 ↔ I.member (P 1) 583)
    (outside : ¬ I.member (P 1) 423) : ¬ (D 272 = 121 ∧ D 1288 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1303 1862 1288 0 h2310 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 123 423 583 390 121 h2310 (orbit_sides I D C E 272 581 272 121 390 430 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_089 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 540) : ¬ (D 273 = 1085 ∧ D 1239 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1352 1862 1265 58 h2310 (orbit_sides I D C E 1239 1771 1239 58 1288 1265 signedB (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 540 1352 273 1085 h2190 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_090 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 929 ↔ I.member (P 1) 209)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 278 = 2165 ∧ D 772 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 209 484 1353 2165 h4049 (orbit_sides I D C E 278 1896 278 2165 812 1353 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_091 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 399 ↔ I.member (P 1) 2113)
    (outside : ¬ I.member (P 1) 1741) : ¬ (D 287 = 242 ∧ D 317 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 399 569 396 242 h2190 (orbit_sides I D C E 287 684 287 242 409 396 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 1741 2113 403 89 h3885 (orbit_sides I D C E 317 609 317 89 403 480 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_092 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1016) : ¬ (D 287 = 242 ∧ D 968 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 399 569 396 242 h2190 (orbit_sides I D C E 287 684 287 242 409 396 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 399 1016 968 0 h4051 signedB (by decide)
  have fromPositive := positiveLine.mpr h2756
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_093 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (sameCell : I.member (P 1) 399 ↔ I.member (P 1) 1879)
    (outside : ¬ I.member (P 1) 1374) : ¬ (D 287 = 242 ∧ D 1319 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 399 569 396 242 h2190 (orbit_sides I D C E 287 684 287 242 409 396 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1374 1879 1374 58 h2187 (orbit_sides I D C E 1319 1928 1319 58 1374 1342 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_094 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2190 : I.member (P 1) 3)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 903 ↔ I.member (P 1) 417)
    (outside : ¬ I.member (P 1) 682) : ¬ (D 292 = 121 ∧ D 795 = 135) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 417 682 414 121 h2190 (orbit_sides I D C E 292 585 292 121 386 414 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_095 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1916)
    (outside : ¬ I.member (P 1) 295) : ¬ (D 292 = 2175 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 295 1916 292 2175 h2190 signedA (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_080
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_081
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_082
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_083
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_084
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_085
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_086
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_087
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_088
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_089
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_090
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_091
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_092
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_093
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_094
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_095
