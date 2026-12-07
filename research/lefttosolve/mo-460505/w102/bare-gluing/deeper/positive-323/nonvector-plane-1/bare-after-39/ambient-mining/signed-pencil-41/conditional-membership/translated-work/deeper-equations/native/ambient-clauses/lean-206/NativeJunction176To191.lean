import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_176 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 812 = 469 ∧ D 826 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 875 849 35 h3885 (orbit_sides I D C E 826 1666 826 35 849 875 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 875 1944 1035 469 h2756 (orbit_sides I D C E 812 1847 812 469 1035 1423 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_177 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 368) : ¬ (D 812 = 494 ∧ D 1051 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1299 1864 812 494 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 368 1299 1208 89 h3885 (orbit_sides I D C E 1051 2062 1051 89 1128 1208 signedB (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_178 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1703) : ¬ (D 812 = 494 ∧ D 1219 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1299 1864 812 494 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 1299 1703 1296 89 h2190 (orbit_sides I D C E 1219 1786 1219 89 1296 1385 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_179 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1761) : ¬ (D 812 = 494 ∧ D 1245 = 135) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1299 1864 812 494 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1299 1761 1299 135 h2187 (orbit_sides I D C E 1245 1815 1245 135 1299 1434 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_180 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1869) : ¬ (D 812 = 494 ∧ D 1299 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1299 1864 812 494 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1299 1869 1299 0 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h4051
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_181 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 812 = 502 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 484 787 812 502 h4049 signedA (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_182 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h2388 : I.member (P 1) 201)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1579) : ¬ (D 812 = 509 ∧ D 1288 = 189) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 123 1249 1288 189 h4049 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 201 1249 1579 1318 509 h2388 (orbit_sides I D C E 812 2127 812 509 1318 1068 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_183 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 812 = 549 ∧ D 826 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 875 849 35 h3885 (orbit_sides I D C E 826 1666 826 35 849 875 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 875 812 549 h4051 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_184 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 812 = 551 ∧ D 1135 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 764 1135 35 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 484 764 812 551 h4049 signedA (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_185 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 812 = 590 ∧ D 826 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 875 849 35 h3885 (orbit_sides I D C E 826 1666 826 35 849 875 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 484 875 812 590 h4049 signedA (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_186 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1916)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 812 = 701 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 1378 1916 812 701 h2756 signedA (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_187 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1920) : ¬ (D 826 = 35 ∧ D 1035 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 875 849 35 h3885 (orbit_sides I D C E 826 1666 826 35 849 875 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 875 1920 1035 121 h2756 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_188 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 1612) : ¬ (D 929 = 0 ∧ D 1046 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 490 929 1056 121 h4051 (orbit_sides I D C E 1046 2102 1046 121 1056 1177 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 929 1612 929 0 h2187 signedA (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_189 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1949) : ¬ (D 979 = 0 ∧ D 1218 = 242) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 979 1698 1218 242 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 979 1949 979 0 h2187 signedA (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_190 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h2756 : I.member (P 1) 569)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 1861) : ¬ (D 1011 = 89 ∧ D 1176 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 569 928 1011 89 h4049 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 928 1861 1176 0 h2677 signedB (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_191 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 2022) : ¬ (D 1011 = 89 ∧ D 1339 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1091 1698 1339 0 h2677 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1091 2022 1091 89 h2187 (orbit_sides I D C E 1011 2102 1011 89 1091 1177 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_176
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_177
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_178
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_179
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_180
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_181
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_182
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_183
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_184
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_185
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_186
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_187
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_188
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_189
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_190
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_191
