import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_192 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1861) : ¬ (D 1012 = 89 ∧ D 1046 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 490 929 1056 121 h4051 (orbit_sides I D C E 1046 2102 1046 121 1056 1177 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 929 1861 1089 89 h2756 (orbit_sides I D C E 1012 2101 1012 89 1089 1178 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_193 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 773 ↔ I.member (P 1) 1315)
    (outside : ¬ I.member (P 1) 1874) : ¬ (D 1012 = 89 ∧ D 1315 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 773 1862 1012 89 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1315 1874 1315 0 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_194 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 773 ↔ I.member (P 1) 1315)
    (outside : ¬ I.member (P 1) 1763) : ¬ (D 1012 = 89 ∧ D 1447 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 773 1862 1012 89 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 1315 1763 1447 0 h2388 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_195 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2388 : I.member (P 1) 201)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 2185) : ¬ (D 1052 = 89 ∧ D 1218 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 979 1698 1218 242 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 979 2185 1129 89 h2388 (orbit_sides I D C E 1052 2061 1052 89 1129 1206 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_196 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1916)
    (outside : ¬ I.member (P 1) 1242) : ¬ (D 1135 = 58 ∧ D 1242 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1242 1916 1242 242 h2187 signedB (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_197 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 1352 ↔ I.member (P 1) 338)
    (outside : ¬ I.member (P 1) 1243) : ¬ (D 1187 = 0 ∧ D 1239 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1352 1862 1265 58 h2310 (orbit_sides I D C E 1239 1771 1239 58 1288 1265 signedB (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 338 1243 1187 0 h3885 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_198 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1460) : ¬ (D 1218 = 242 ∧ D 1219 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 979 1698 1218 242 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 979 1460 1385 89 h2756 (orbit_sides I D C E 1219 1786 1219 89 1296 1385 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_199 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (sameCell : I.member (P 1) 1352 ↔ I.member (P 1) 137)
    (outside : ¬ I.member (P 1) 1243) : ¬ (D 1227 = 242 ∧ D 1239 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1352 1862 1265 58 h2310 (orbit_sides I D C E 1239 1771 1239 58 1288 1265 signedB (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 137 1243 1227 242 h4049 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp (sameCell.mp fromPositive))

theorem support19_33_binary_200 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 179) : ¬ (D 1231 = 121 ∧ D 1288 = 189) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 123 1249 1288 189 h4049 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 179 1249 1231 121 h4051 signedA (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_201 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 211) : ¬ (D 1239 = 35 ∧ D 1263 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1326 1862 1239 35 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 211 1326 1263 242 h4051 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_202 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1806) : ¬ (D 1239 = 58 ∧ D 1267 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1352 1862 1265 58 h2310 (orbit_sides I D C E 1239 1771 1239 58 1288 1265 signedA (by decide)).2 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1352 1806 1352 242 h2187 (orbit_sides I D C E 1267 1891 1267 242 1389 1352 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_203 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2388 : I.member (P 1) 201)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1920) : ¬ (D 1278 = 121 ∧ D 1288 = 189) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 123 1249 1288 189 h4049 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 1249 1920 1318 121 h2388 (orbit_sides I D C E 1278 1840 1278 121 1318 1412 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_204 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1855) : ¬ (D 1288 = 0 ∧ D 1290 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1303 1862 1288 0 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1303 1855 1303 242 h2187 (orbit_sides I D C E 1290 1868 1290 242 1415 1303 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_205 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1868) : ¬ (D 1288 = 0 ∧ D 1303 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1303 1862 1288 0 h2310 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1303 1868 1303 0 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mp fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_192
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_193
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_194
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_195
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_196
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_197
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_198
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_199
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_200
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_201
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_202
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_203
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_204
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_205
