import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_096 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 773 ↔ I.member (P 1) 436)
    (outside : ¬ I.member (P 1) 179) : ¬ (D 296 = 121 ∧ D 1012 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 773 1862 1012 89 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 179 436 418 121 h2677 (orbit_sides I D C E 296 593 296 121 378 418 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_097 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1653)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 301 = 1330 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 1653 812 1330 h4051 (orbit_sides I D C E 301 1110 301 1330 812 1110 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_098 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 517) : ¬ (D 305 = 1114 ∧ D 1239 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1326 1862 1239 35 h2310 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 517 1326 305 1114 h2187 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_099 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 313 = 1934 ∧ D 1143 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 490 962 1178 35 h4049 (orbit_sides I D C E 1143 2078 1143 35 1178 1201 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 962 1378 1122 1934 h2756 (orbit_sides I D C E 313 1621 313 1934 1122 812 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_100 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 413 ↔ I.member (P 1) 1980)
    (outside : ¬ I.member (P 1) 1458) : ¬ (D 315 = 89 ∧ D 332 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 413 1698 332 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 1458 1980 404 89 h4049 (orbit_sides I D C E 315 611 315 89 404 481 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_101 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 238 ↔ I.member (P 1) 2112)
    (outside : ¬ I.member (P 1) 1742) : ¬ (D 315 = 89 ∧ D 477 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 1742 2112 404 89 h3885 (orbit_sides I D C E 315 611 315 89 404 481 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_102 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 80 ↔ I.member (P 1) 526)
    (outside : ¬ I.member (P 1) 397) : ¬ (D 317 = 89 ∧ D 319 = 2148) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 80 1698 319 2148 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 397 526 403 89 h2190 (orbit_sides I D C E 317 609 317 89 403 480 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_103 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1419) : ¬ (D 318 = 121 ∧ D 1008 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 411 490 318 121 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 411 1419 1008 0 h3885 signedB (by decide)
  have fromPositive := positiveLine.mpr h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_104 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (sameCell : I.member (P 1) 411 ↔ I.member (P 1) 1878)
    (outside : ¬ I.member (P 1) 965) : ¬ (D 318 = 121 ∧ D 1024 = 135) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 411 490 318 121 h2388 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 965 1878 1213 135 h2677 (orbit_sides I D C E 1024 2066 1024 135 1078 1213 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h2677
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_105 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 974) : ¬ (D 318 = 242 ∧ D 802 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 280 490 331 242 h2388 (orbit_sides I D C E 318 653 318 242 443 331 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 280 974 968 89 h4049 (orbit_sides I D C E 802 1582 802 89 888 968 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_106 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1137) : ¬ (D 318 = 242 ∧ D 968 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 280 490 331 242 h2388 (orbit_sides I D C E 318 653 318 242 443 331 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 280 1137 968 0 h4049 signedB (by decide)
  have fromPositive := positiveLine.mpr h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_107 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 318 = 242 ∧ D 1052 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 280 490 331 242 h2388 (orbit_sides I D C E 318 653 318 242 443 331 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 280 1378 1129 89 h3885 (orbit_sides I D C E 1052 2061 1052 89 1129 1206 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_108 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 571) : ¬ (D 332 = 1617 ∧ D 413 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 413 1698 332 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 413 571 413 0 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_109 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (sameCell : I.member (P 1) 413 ↔ I.member (P 1) 1980)
    (outside : ¬ I.member (P 1) 1173) : ¬ (D 332 = 1617 ∧ D 1059 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 413 1698 332 1617 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1173 1980 1059 0 h2310 signedB (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_110 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 1303 ↔ I.member (P 1) 583)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 340 = 1718 ∧ D 1288 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1303 1862 1288 0 h2310 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 583 812 1718 h4051 (orbit_sides I D C E 340 1621 340 1718 1149 812 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_111 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 368) : ¬ (D 368 = 930 ∧ D 1288 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1303 1862 1288 0 h2310 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 368 1303 368 930 h2187 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_096
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_097
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_098
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_099
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_100
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_101
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_102
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_103
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_104
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_105
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_106
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_107
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_108
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_109
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_110
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_111
