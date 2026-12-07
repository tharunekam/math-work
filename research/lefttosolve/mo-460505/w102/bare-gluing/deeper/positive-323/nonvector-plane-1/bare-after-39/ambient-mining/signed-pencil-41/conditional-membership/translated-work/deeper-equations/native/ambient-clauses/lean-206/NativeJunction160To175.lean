import NativeJunctionOrbit

namespace PlaneTranslateCertificate.JunctionFamily

theorem support19_33_binary_160 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 720) : ¬ (D 772 = 89 ∧ D 1046 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 720 929 1046 0 h4051 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_161 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 491) : ¬ (D 772 = 89 ∧ D 1176 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 491 929 1176 0 h4049 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_162 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1860) : ¬ (D 772 = 89 ∧ D 1177 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 929 849 89 h3885 (orbit_sides I D C E 772 1612 772 89 849 929 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 490 929 1860 1177 0 h2677 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_163 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 283) : ¬ (D 772 = 89 ∧ D 1218 = 121) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 490 1209 1339 121 h3885 (orbit_sides I D C E 1218 1819 1218 121 1339 1451 signedB (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 283 1209 849 89 h4051 (orbit_sides I D C E 772 1612 772 89 849 929 signedA (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2677
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_164 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1944) : ¬ (D 795 = 135 ∧ D 812 = 257) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 903 1944 1066 257 h2756 (orbit_sides I D C E 812 1875 812 257 1066 1320 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_165 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 795 = 135 ∧ D 812 = 580) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 903 812 580 h4051 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_166 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 484) : ¬ (D 795 = 135 ∧ D 812 = 699) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 484 903 812 699 h4049 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_167 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2756 : I.member (P 1) 569)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1726) : ¬ (D 795 = 135 ∧ D 1066 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 903 1726 1066 0 h2756 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_168 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 514) : ¬ (D 795 = 135 ∧ D 1202 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 0 903 849 135 h3885 (orbit_sides I D C E 795 1563 795 135 849 903 signedA (by decide)).1 (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 514 903 1202 0 h4049 signedB (by decide)
  have fromPositive := positiveLine.mp h2187
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_169 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 812 = 274 ∧ D 1239 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1326 1862 1239 35 h2310 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 1326 812 274 h4051 signedA (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_170 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h3885 : I.member (P 1) 1698)
    (h4049 : I.member (P 1) 1862)
    (outside : ¬ I.member (P 1) 517) : ¬ (D 812 = 292 ∧ D 1239 = 35) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 123 1326 1862 1239 35 h2310 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1698 517 1326 1366 292 h3885 (orbit_sides I D C E 812 1913 812 292 1101 1366 signedA (by decide)).2 (by decide)
  have fromPositive := positiveLine.mpr h4049
  exact outside (negativeLine.mpr fromPositive)

theorem support19_33_binary_171 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2190 : I.member (P 1) 3)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1703) : ¬ (D 812 = 319 ∧ D 1219 = 89) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1299 1698 812 319 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 3 1299 1703 1296 89 h2190 (orbit_sides I D C E 1219 1786 1219 89 1296 1385 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_172 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1761) : ¬ (D 812 = 319 ∧ D 1245 = 135) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1299 1698 812 319 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1299 1761 1299 135 h2187 (orbit_sides I D C E 1245 1815 1245 135 1299 1434 signedB (by decide)).1 (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_173 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2187 : I.member (P 1) 0)
    (h2677 : I.member (P 1) 490)
    (h3885 : I.member (P 1) 1698)
    (outside : ¬ I.member (P 1) 1869) : ¬ (D 812 = 319 ∧ D 1299 = 0) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 490 1299 1698 812 319 h2677 signedA (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 0 1299 1869 1299 0 h2187 signedB (by decide)
  have fromPositive := positiveLine.mpr h3885
  exact outside (negativeLine.mp fromPositive)

theorem support19_33_binary_174 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2756 : I.member (P 1) 569)
    (h4051 : I.member (P 1) 1864)
    (sameCell : I.member (P 1) 787 ↔ I.member (P 1) 1653)
    (outside : ¬ I.member (P 1) 1378) : ¬ (D 812 = 438 ∧ D 1135 = 58) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 569 787 1135 58 h4051 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 569 1378 1653 812 438 h2756 signedA (by decide)
  have fromPositive := positiveLine.mp h2756
  exact outside (negativeLine.mpr (sameCell.mp fromPositive))

theorem support19_33_binary_175 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P : Nat → Plane)
    (h2310 : I.member (P 1) 123)
    (h4049 : I.member (P 1) 1862)
    (h4051 : I.member (P 1) 1864)
    (outside : ¬ I.member (P 1) 243) : ¬ (D 812 = 440 ∧ D 1288 = 189) := by
  intro simultaneous
  obtain ⟨signedA,signedB⟩ := simultaneous
  have positiveLine := NativeBinary.line_membership_iff I D C E (P 1) 1862 123 1249 1288 189 h4049 signedB (by decide)
  have negativeLine := NativeBinary.line_membership_iff I D C E (P 1) 1864 243 1249 812 440 h4051 signedA (by decide)
  have fromPositive := positiveLine.mp h2310
  exact outside (negativeLine.mpr fromPositive)

end PlaneTranslateCertificate.JunctionFamily

#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_160
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_161
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_162
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_163
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_164
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_165
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_166
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_167
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_168
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_169
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_170
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_171
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_172
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_173
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_174
#print axioms PlaneTranslateCertificate.JunctionFamily.support19_33_binary_175
