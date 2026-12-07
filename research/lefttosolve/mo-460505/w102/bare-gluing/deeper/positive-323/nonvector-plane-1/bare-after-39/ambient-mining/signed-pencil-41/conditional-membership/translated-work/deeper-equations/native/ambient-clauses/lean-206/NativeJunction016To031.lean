import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_016 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1406) : ¬ (D 14 = 128 ∧ D 1428 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 14 123 14 128 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 14 1406 1428 0 h4049 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_017 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 202) : ¬ (D 36 = 89 ∧ D 477 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 202 238 161 89 h2187 (orbit_sides I D C E 36 161 36 89 125 161 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_018 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1825) : ¬ (D 37 = 0 ∧ D 441 = 808) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1698 1788 1339 808 h2677 (orbit_sides I D C E 441 1339 441 808 1141 1339 signedB (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 1788 1825 37 0 h4049 signedA (by decide)
  have fromPositive := positiveLine.mp h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_019 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 167) : ¬ (D 37 = 0 ∧ D 477 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 167 238 37 0 h2388 signedA (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_020 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1781) : ¬ (D 37 = 89 ∧ D 443 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 201 490 1901 443 1617 h2388 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 1781 1901 160 89 h4051 (orbit_sides I D C E 37 160 37 89 123 160 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_021 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1) : ¬ (D 37 = 89 ∧ D 477 = 1617) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 238 1864 477 1617 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 1 238 160 89 h2388 (orbit_sides I D C E 37 160 37 89 123 160 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_022 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1692) : ¬ (D 37 = 89 ∧ D 477 = 1981) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 74 123 37 89 h2187 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 74 1692 477 1981 h2756 signedB (by decide)
  have fromPositive := positiveLine.mpr h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_023 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 399 ↔ I.member (P 1) 1879)
    (outside : ¬ I.member (P 1) 1702) : ¬ (D 102 = 58 ∧ D 287 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 3 399 569 396 242 h2190 (orbit_sides I D C E 287 684 287 242 409 396 signedB (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 1702 1879 160 58 h4049 (orbit_sides I D C E 102 226 102 58 160 128 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_024 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (outside : ¬ I.member (P 1) 1078) : ¬ (D 112 = 14 ∧ D 463 = 808) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 224 123 14 h2187 (orbit_sides I D C E 112 226 112 14 123 128 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 224 1078 463 808 h2677 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_025 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (outside : ¬ I.member (P 1) 1038) : ¬ (D 112 = 14 ∧ D 463 = 930) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 224 123 14 h2187 (orbit_sides I D C E 112 226 112 14 123 128 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 224 1038 463 930 h2677 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_026 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (outside : ¬ I.member (P 1) 1599) : ¬ (D 112 = 14 ∧ D 463 = 1977) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 224 123 14 h2187 (orbit_sides I D C E 112 226 112 14 123 128 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 224 1599 463 1977 h2677 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_027 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 112 = 25 ∧ D 285 = 2182) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 199 484 1373 2182 h4049 (orbit_sides I D C E 285 1906 285 2182 812 1373 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_028 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2677 : I.member (P 1) 490)
    (sameCell : I.member (P 1) 226 ↔ I.member (P 1) 199)
    (outside : ¬ I.member (P 1) 407) : ¬ (D 112 = 25 ∧ D 316 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 199 407 447 121 h2677 (orbit_sides I D C E 316 642 316 121 329 447 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_029 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 112 = 25 ∧ D 371 = 2090) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 226 243 1278 2090 h4051 (orbit_sides I D C E 371 1746 371 2090 812 1278 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_030 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 112 = 25 ∧ D 389 = 1198) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 226 1378 389 1198 h2756 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_031 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h2756 : I.member (P 1) 569)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 112 = 25 ∧ D 389 = 1764) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 0 123 226 123 25 h2187 (orbit_sides I D C E 112 237 112 25 128 123 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 226 1944 389 1764 h2756 signedB (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_016
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_017
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_018
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_019
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_020
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_021
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_022
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_023
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_024
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_025
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_026
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_027
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_028
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_029
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_030
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_031
