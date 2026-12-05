import ConditionalIntersectionLines

namespace PlaneTranslateCertificate

private theorem doubleMove {Plane : Type} {I : Incidence (Fin 2187) Plane} {D : Nat → Nat}
    (E : SignedEncoding I D) (s x y : Fin 2187) (h : addDigits 7 s.val x.val = y.val) :
    I.translatePoint s x = y := Fin.ext ((E.pointAction s x).trans h)

/-- Original-coordinate incidence consequence for the specimen 323 signed case 911. -/
theorem short1271_of_double911 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (E : SignedEncoding I D) (p156 : Plane)
    [Decidable (I.collinear 1972 243 785)]
    (h156_785 : I.member p156 785)
    (h156_1972 : I.member p156 1972)
    (h156_243 : I.member p156 243)
    (h156_0 : I.member p156 0)
    (n156_1271 : ¬ I.member p156 1271) : D 1271 = 0 := by
  have outside : ¬ I.member p156 (I.translatePoint 1271 0) := by
    rw [doubleMove E 1271 0 1271 (by decide)]
    exact n156_1271
  have line := line_of_separated_planes I p156 p156 1271 785 1972 243 0 1972 243 785
    h156_785 h156_1972 h156_243 h156_0
    (doubleMove E 1271 785 1972 (by decide))
    (doubleMove E 1271 1972 243 (by decide))
    (doubleMove E 1271 243 785 (by decide))
    h156_1972 h156_243 h156_785 outside
  have h := (E.sums 1972 243 785 line).1
  change D 1271 = 0 at h
  exact h

#print axioms short1271_of_double911

/-- Original-coordinate incidence consequence for the specimen 323 signed case 1249. -/
theorem contradiction_of_double1249 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (E : SignedEncoding I D) (p1403 p61 p50 : Plane)
    (h1403_568 : I.member p1403 568)
    (h1403_720 : I.member p1403 720)
    (h1403_1857 : I.member p1403 1857)
    (h1403_0 : I.member p1403 0)
    (h61_88 : I.member p61 88)
    (h61_240 : I.member p61 240)
    (h61_2097 : I.member p61 2097)
    (n61_249 : ¬ I.member p61 249)
    (h50_199 : I.member p50 199)
    (h50_0 : I.member p50 0)
    (n50_2109 : ¬ I.member p50 2109) : False := by
  have outside : ¬ I.member p61 (I.translatePoint 249 0) := by
    rw [doubleMove E 249 0 249 (by decide)]
    exact n61_249
  have mx := doubleMove E 120 88 199 (by decide)
  have my := doubleMove E 120 240 0 (by decide)
  have mz := doubleMove E 120 2097 2109 (by decide)
  apply translated_conflict I p1403 p61 p50 249 120 568 720 1857 0 88 240 2097
    h1403_568 h1403_720 h1403_1857 h1403_0
    (doubleMove E 249 568 88 (by decide))
    (doubleMove E 249 720 240 (by decide))
    (doubleMove E 249 1857 2097 (by decide))
    h61_88 h61_240 h61_2097 outside
  · rw [mx, my]
    decide
  · rw [mx]
    exact h50_199
  · rw [my]
    exact h50_0
  · rw [mz]
    exact n50_2109

#print axioms contradiction_of_double1249

/-- Original-coordinate incidence consequence for the specimen 323 signed case 1777. -/
theorem contradiction_of_double1777 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (E : SignedEncoding I D) (p3317 p11 p129 : Plane)
    (h3317_1887 : I.member p3317 1887)
    (h3317_1805 : I.member p3317 1805)
    (h3317_55 : I.member p3317 55)
    (h3317_0 : I.member p3317 0)
    (h11_1916 : I.member p11 1916)
    (h11_1831 : I.member p11 1831)
    (h11_0 : I.member p11 0)
    (n11_29 : ¬ I.member p11 29)
    (h129_85 : I.member p129 85)
    (h129_0 : I.member p129 0)
    (n129_1448 : ¬ I.member p129 1448) : False := by
  have outside : ¬ I.member p11 (I.translatePoint 29 0) := by
    rw [doubleMove E 29 0 29 (by decide)]
    exact n11_29
  have mx := doubleMove E 1448 1916 85 (by decide)
  have my := doubleMove E 1448 1831 0 (by decide)
  have mz := doubleMove E 1448 0 1448 (by decide)
  apply translated_conflict I p3317 p11 p129 29 1448 1887 1805 55 0 1916 1831 0
    h3317_1887 h3317_1805 h3317_55 h3317_0
    (doubleMove E 29 1887 1916 (by decide))
    (doubleMove E 29 1805 1831 (by decide))
    (doubleMove E 29 55 0 (by decide))
    h11_1916 h11_1831 h11_0 outside
  · rw [mx, my]
    decide
  · rw [mx]
    exact h129_85
  · rw [my]
    exact h129_0
  · rw [mz]
    exact n129_1448

#print axioms contradiction_of_double1777

/-- Original-coordinate incidence consequence for the specimen 323 signed case 28. -/
theorem sum1722_of_doubleRow28 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (E : SignedEncoding I D) (p730 p231 : Plane)
    [Decidable (I.collinear 487 131 2160)]
    (h730_11 : I.member p730 11)
    (h730_354 : I.member p730 354)
    (h730_1684 : I.member p730 1684)
    (h730_0 : I.member p730 0)
    (h231_487 : I.member p231 487)
    (h231_131 : I.member p231 131)
    (h231_2160 : I.member p231 2160)
    (n231_506 : ¬ I.member p231 506) : D 373 = 1722 := by
  have outside : ¬ I.member p231 (I.translatePoint 506 0) := by
    rw [doubleMove E 506 0 506 (by decide)]
    exact n231_506
  have line := line_of_separated_planes I p730 p231 506 11 354 1684 0 487 131 2160
    h730_11 h730_354 h730_1684 h730_0
    (doubleMove E 506 11 487 (by decide))
    (doubleMove E 506 354 131 (by decide))
    (doubleMove E 506 1684 2160 (by decide))
    h231_487 h231_131 h231_2160 outside
  have h := (E.sums 487 131 2160 line).1
  change D 373 = 1722 at h
  exact h

#print axioms sum1722_of_doubleRow28

/-- Original-coordinate incidence consequence for the specimen 323 signed case 61. -/
theorem sum1825_of_doubleRow61 {Plane : Type} (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (E : SignedEncoding I D) (p808 p569 : Plane)
    [Decidable (I.collinear 0 342 1510)]
    (h808_0 : I.member p808 0)
    (h808_342 : I.member p808 342)
    (h808_1510 : I.member p808 1510)
    (h808_17 : I.member p808 17)
    (h569_0 : I.member p569 0)
    (h569_342 : I.member p569 342)
    (h569_1510 : I.member p569 1510)
    (n569_17 : ¬ I.member p569 17) : D 342 = 1825 := by
  have outside : ¬ I.member p569 (I.translatePoint 0 17) := by
    rw [doubleMove E 0 17 17 (by decide)]
    exact n569_17
  have line := line_of_separated_planes I p808 p569 0 0 342 1510 17 0 342 1510
    h808_0 h808_342 h808_1510 h808_17
    (doubleMove E 0 0 0 (by decide))
    (doubleMove E 0 342 342 (by decide))
    (doubleMove E 0 1510 1510 (by decide))
    h569_0 h569_342 h569_1510 outside
  have h := (E.sums 0 342 1510 line).1
  change D 342 = 1825 at h
  exact h

#print axioms sum1825_of_doubleRow61

end PlaneTranslateCertificate
