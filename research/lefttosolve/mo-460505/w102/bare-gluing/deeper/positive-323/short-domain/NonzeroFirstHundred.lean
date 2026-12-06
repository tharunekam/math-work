import SignedThirdExclusion

namespace W102.NonzeroFirstHundred
open PlaneTranslateCertificate

private theorem step {Plane : Type} {I : Incidence (Fin 2187) Plane} {D : Nat → Nat}
    (C : SignedPairCompletion I D) (P : Plane) (x y z : Fin 2187) (d t : Nat)
    (ne : x ≠ y) (xP : I.member P x) (yP : I.member P y)
    (axis : pairAxis x.val y.val = d) (value : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.member P z := by
  obtain ⟨v, col, encoded⟩ := C.through x y ne
  rw [axis, value] at encoded
  have same : v = z := Fin.ext (encoded.trans third)
  rw [← same]
  exact I.lineClosed P x y v ne xP yP col

private def inside {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | a :: t => p a ∧ inside p t

private theorem allInside {α : Type} {p : α → Prop} {l : List α} :
    inside p l → ∀ a ∈ l, p a := by
  induction l with
  | nil =>
    intro h a ha
    cases ha
  | cons b t ih =>
    intro h a ha
    rcases List.mem_cons.mp ha with e | e
    · cases e
      exact h.1
    · exact ih h.2 a e


private theorem lineFrom {Plane : Type} {I : Incidence (Fin 2187) Plane} {D : Nat → Nat}
    (C : SignedPairCompletion I D) (x y z : Fin 2187) (d t : Nat)
    (ne : x ≠ y) (axis : pairAxis x.val y.val = d) (value : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.collinear x y z := by
  obtain ⟨v, col, encoded⟩ := C.through x y ne
  rw [axis, value] at encoded
  have same : v = z := Fin.ext (encoded.trans third)
  rw [← same]
  exact col

namespace D30T405

private def joint0Labels : List (Fin 2187) :=
  [0, 137, 145, 338, 380, 389, 530, 762, 808, 873, 930, 1249, 1803, 2159, 799, 1057, 1081, 1083, 1108, 1410, 1417, 1420, 355, 691, 360, 1511, 621, 661]

private def terminalLabels : List (Fin 2187) :=
  [465, 627, 1184, 1115, 1548, 1568, 10, 82, 0, 30, 597, 567, 405, 1247, 435, 1298, 1217, 60, 893, 1055, 548, 828, 923, 1085, 953, 1946, 1277, 2107]

/-- The original signed rows and the 27-point plane bound exclude the given sum. -/
theorem specimen323_excludes_30_405 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (signed3 : D 3 = 1856)
    (signed5 : D 5 = 32)
    (signed9 : D 9 = 1842)
    (signed16 : D 16 = 377)
    (signed29 : D 29 = 392)
    (signed33 : D 33 = 393)
    (signed47 : D 47 = 765)
    (signed81 : D 81 = 810)
    (signed99 : D 99 = 92)
    (signed244 : D 244 = 972)
    (signed262 : D 262 = 254)
    (signed282 : D 282 = 472)
    (signed356 : D 356 = 1102)
    (signed365 : D 365 = 607)
    (signed405 : D 405 = 1055)
    (signed731 : D 731 = 972)
    (signed749 : D 749 = 1102)
    (signed785 : D 785 = 765)
    (signed808 : D 808 = 1621)
    (signed809 : D 809 = 650)
    (signed1255 : D 1255 = 483)
    (signed1425 : D 1425 = 1842)
    (signed1426 : D 1426 = 1788)
    (signed1456 : D 1456 = 650)
    : D 30 ≠ 405 := by
  intro signed30
  have assumptionLine : I.collinear 0 30 465 :=
    lineFrom C 0 30 465 30 405 (by decide) (by decide) signed30 (by decide)
  have signed435 : D 435 = 405 := (E.sums 0 30 465 assumptionLine).2.1
  have signed465 : D 465 = 405 := (E.sums 0 30 465 assumptionLine).2.2
  obtain ⟨F0, f0p389, f0p338, f0p145⟩ := cover 389 338 145
  have f0p530 : I.member F0 530 :=
    step C F0 338 389 530 30 405 (by decide) f0p338 f0p389 (by decide) signed30 (by decide)
  have f0p873 : I.member F0 873 :=
    step C F0 145 389 873 244 972 (by decide) f0p145 f0p389 (by decide) signed244 (by decide)
  have f0p1249 : I.member F0 1249 :=
    step C F0 530 145 1249 356 1102 (by decide) f0p530 f0p145 (by decide) signed356 (by decide)
  have f0p762 : I.member F0 762 :=
    step C F0 1249 873 762 365 607 (by decide) f0p1249 f0p873 (by decide) signed365 (by decide)
  have f0p1803 : I.member F0 1803 :=
    step C F0 762 389 1803 1456 650 (by decide) f0p762 f0p389 (by decide) signed1456 (by decide)
  have f0p808 : I.member F0 808 :=
    step C F0 762 338 808 1426 1788 (by decide) f0p762 f0p338 (by decide) signed1426 (by decide)
  have f0p2159 : I.member F0 2159 :=
    step C F0 1803 338 2159 749 1102 (by decide) f0p1803 f0p338 (by decide) signed749 (by decide)
  have f0p380 : I.member F0 380 :=
    step C F0 2159 389 380 1425 1842 (by decide) f0p2159 f0p389 (by decide) signed1425 (by decide)
  have f0p137 : I.member F0 137 :=
    step C F0 380 145 137 262 254 (by decide) f0p380 f0p145 (by decide) signed262 (by decide)
  have f0p0 : I.member F0 0 :=
    step C F0 137 338 0 282 472 (by decide) f0p137 f0p338 (by decide) signed282 (by decide)
  have f0p930 : I.member F0 930 :=
    step C F0 0 808 930 808 1621 (by decide) f0p0 f0p808 (by decide) signed808 (by decide)
  obtain ⟨G0, g0p1081, g0p1083, g0p1057⟩ := cover 1081 1083 1057
  have g0p1108 : I.member G0 1108 :=
    step C G0 1083 1081 1108 5 32 (by decide) g0p1083 g0p1081 (by decide) signed5 (by decide)
  have g0p1417 : I.member G0 1417 :=
    step C G0 1057 1081 1417 33 393 (by decide) g0p1057 g0p1081 (by decide) signed33 (by decide)
  have g0p1420 : I.member G0 1420 :=
    step C G0 1057 1083 1420 29 392 (by decide) g0p1057 g0p1083 (by decide) signed29 (by decide)
  have g0p1249 : I.member G0 1249 :=
    step C G0 1108 1057 1249 30 405 (by decide) g0p1108 g0p1057 (by decide) signed30 (by decide)
  have g0p0 : I.member G0 0 :=
    step C G0 1420 1417 0 3 1856 (by decide) g0p1420 g0p1417 (by decide) signed3 (by decide)
  have g0p1410 : I.member G0 1410 :=
    step C G0 1249 1420 1410 99 92 (by decide) g0p1249 g0p1420 (by decide) signed99 (by decide)
  have g0p1803 : I.member G0 1803 :=
    step C G0 1410 1057 1803 356 1102 (by decide) g0p1410 g0p1057 (by decide) signed356 (by decide)
  have g0p799 : I.member G0 799 :=
    step C G0 1410 1417 799 16 377 (by decide) g0p1410 g0p1417 (by decide) signed16 (by decide)
  have separate0 : F0 ≠ G0 := by
    intro planes
    subst G0
    have u0p355 : I.member F0 355 :=
      step C F0 799 808 355 9 1842 (by decide) g0p799 f0p808 (by decide) signed9 (by decide)
    have u0p691 : I.member F0 691 :=
      step C F0 1057 338 691 749 1102 (by decide) g0p1057 f0p338 (by decide) signed749 (by decide)
    have u0p360 : I.member F0 360 :=
      step C F0 1081 380 360 785 765 (by decide) g0p1081 f0p380 (by decide) signed785 (by decide)
    have u0p1511 : I.member F0 1511 :=
      step C F0 1108 338 1511 809 650 (by decide) g0p1108 f0p338 (by decide) signed809 (by decide)
    have u0p621 : I.member F0 621 :=
      step C F0 1108 380 621 731 972 (by decide) g0p1108 f0p380 (by decide) signed731 (by decide)
    have u0p661 : I.member F0 661 :=
      step C F0 1108 389 661 749 1102 (by decide) g0p1108 f0p389 (by decide) signed749 (by decide)
    have insideAll : inside (I.member F0) joint0Labels :=
      ⟨g0p0, f0p137, f0p145, f0p338, f0p380, f0p389, f0p530, f0p762, f0p808, f0p873, f0p930, g0p1249, g0p1803, f0p2159, g0p799, g0p1057, g0p1081, g0p1083, g0p1108, g0p1410, g0p1417, g0p1420, u0p355, u0p691, u0p360, u0p1511, u0p621, u0p661, True.intro⟩
    have bound := cap F0 joint0Labels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line0 : I.collinear 0 1249 1803 :=
    Classical.byContradiction fun hn => separate0 (I.uniquePlane F0 G0 0 1249 1803 f0p0 f0p1249 f0p1803 g0p0 g0p1249 g0p1803 hn)
  have signed1249 : D 1249 = 127 := (E.sums 0 1249 1803 line0).1
  have signed1376 : D 1376 = 127 := (E.sums 0 1249 1803 line0).2.1
  have signed1392 : D 1392 = 127 := (E.sums 0 1249 1803 line0).2.2
  obtain ⟨Last, lp465, lp627, lp1184⟩ := cover 465 627 1184
  have lp1115 : I.member Last 1115 :=
    step C Last 627 465 1115 405 1055 (by decide) lp627 lp465 (by decide) signed405 (by decide)
  have lp1548 : I.member Last 1548 :=
    step C Last 1184 465 1548 809 650 (by decide) lp1184 lp465 (by decide) signed809 (by decide)
  have lp1568 : I.member Last 1568 :=
    step C Last 1184 627 1568 1376 127 (by decide) lp1184 lp627 (by decide) signed1376 (by decide)
  have lp10 : I.member Last 10 :=
    step C Last 1548 1115 10 1255 483 (by decide) lp1548 lp1115 (by decide) signed1255 (by decide)
  have lp82 : I.member Last 82 :=
    step C Last 1568 1548 82 47 765 (by decide) lp1568 lp1548 (by decide) signed47 (by decide)
  have lp0 : I.member Last 0 :=
    step C Last 82 10 0 99 92 (by decide) lp82 lp10 (by decide) signed99 (by decide)
  have lp30 : I.member Last 30 :=
    step C Last 0 465 30 465 405 (by decide) lp0 lp465 (by decide) signed465 (by decide)
  have lp597 : I.member Last 597 :=
    step C Last 0 627 597 435 405 (by decide) lp0 lp627 (by decide) signed435 (by decide)
  have lp567 : I.member Last 567 :=
    step C Last 30 627 567 465 405 (by decide) lp30 lp627 (by decide) signed465 (by decide)
  have lp405 : I.member Last 405 :=
    step C Last 597 465 405 465 405 (by decide) lp597 lp465 (by decide) signed465 (by decide)
  have lp1247 : I.member Last 1247 :=
    step C Last 597 30 1247 405 1055 (by decide) lp597 lp30 (by decide) signed405 (by decide)
  have lp435 : I.member Last 435 :=
    step C Last 567 465 435 435 405 (by decide) lp567 lp465 (by decide) signed435 (by decide)
  have lp1298 : I.member Last 1298 :=
    step C Last 567 82 1298 244 972 (by decide) lp567 lp82 (by decide) signed244 (by decide)
  have lp1217 : I.member Last 1217 :=
    step C Last 567 0 1217 405 1055 (by decide) lp567 lp0 (by decide) signed405 (by decide)
  have lp60 : I.member Last 60 :=
    step C Last 567 597 60 30 405 (by decide) lp567 lp597 (by decide) signed30 (by decide)
  have lp893 : I.member Last 893 :=
    step C Last 405 0 893 405 1055 (by decide) lp405 lp0 (by decide) signed405 (by decide)
  have lp1055 : I.member Last 1055 :=
    step C Last 405 567 1055 405 1055 (by decide) lp405 lp567 (by decide) signed405 (by decide)
  have lp548 : I.member Last 548 :=
    step C Last 435 1184 548 749 1102 (by decide) lp435 lp1184 (by decide) signed749 (by decide)
  have lp828 : I.member Last 828 :=
    step C Last 435 82 828 356 1102 (by decide) lp435 lp82 (by decide) signed356 (by decide)
  have lp923 : I.member Last 923 :=
    step C Last 435 30 923 405 1055 (by decide) lp435 lp30 (by decide) signed405 (by decide)
  have lp1085 : I.member Last 1085 :=
    step C Last 435 597 1085 405 1055 (by decide) lp435 lp597 (by decide) signed405 (by decide)
  have lp953 : I.member Last 953 :=
    step C Last 1217 1247 953 30 405 (by decide) lp1217 lp1247 (by decide) signed30 (by decide)
  have lp1946 : I.member Last 1946 :=
    step C Last 1217 1298 1946 81 810 (by decide) lp1217 lp1298 (by decide) signed81 (by decide)
  have lp1277 : I.member Last 1277 :=
    step C Last 60 627 1277 405 1055 (by decide) lp60 lp627 (by decide) signed405 (by decide)
  have lp2107 : I.member Last 2107 :=
    step C Last 893 1217 2107 405 1055 (by decide) lp893 lp1217 (by decide) signed405 (by decide)
  have insideAll : inside (I.member Last) terminalLabels :=
    ⟨lp465, lp627, lp1184, lp1115, lp1548, lp1568, lp10, lp82, lp0, lp30, lp597, lp567, lp405, lp1247, lp435, lp1298, lp1217, lp60, lp893, lp1055, lp548, lp828, lp923, lp1085, lp953, lp1946, lp1277, lp2107, True.intro⟩
  have bound := cap Last terminalLabels (by decide) (allInside insideAll)
  exact (by decide : ¬ (28 ≤ 27)) bound

end D30T405

namespace D30T1408

private def joint0Labels : List (Fin 2187) :=
  [0, 3, 367, 1808, 1855, 1862, 6, 13, 75, 1063, 1089, 1426, 1445, 1790, 1811, 1859, 2085, 1856, 84, 85, 4, 369, 398, 1414, 734, 2108, 1854, 1417]

private def terminalLabels : List (Fin 2187) :=
  [35, 29, 8, 1804, 1, 1383, 363, 81, 0, 243, 28, 89, 735, 2, 729, 1861, 731, 11, 62, 27, 278, 3, 83, 10, 737, 249, 816, 1859]

/-- The original signed rows and the 27-point plane bound exclude the given sum. -/
theorem specimen323_excludes_30_1408 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (signed1 : D 1 = 0)
    (signed3 : D 3 = 1856)
    (signed4 : D 4 = 734)
    (signed5 : D 5 = 32)
    (signed9 : D 9 = 1842)
    (signed10 : D 10 = 92)
    (signed16 : D 16 = 377)
    (signed27 : D 27 = 32)
    (signed28 : D 28 = 108)
    (signed33 : D 33 = 393)
    (signed35 : D 35 = 112)
    (signed47 : D 47 = 765)
    (signed81 : D 81 = 810)
    (signed88 : D 88 = 327)
    (signed243 : D 243 = 254)
    (signed282 : D 282 = 472)
    (signed298 : D 298 = 2049)
    (signed299 : D 299 = 281)
    (signed337 : D 337 = 392)
    (signed364 : D 364 = 2108)
    (signed365 : D 365 = 607)
    (signed405 : D 405 = 1055)
    (signed784 : D 784 = 349)
    (signed809 : D 809 = 650)
    (signed1417 : D 1417 = 1856)
    (signed1419 : D 1419 = 2098)
    (signed1421 : D 1421 = 1936)
    (signed1425 : D 1425 = 1842)
    (signed1426 : D 1426 = 1788)
    (signed1444 : D 1444 = 2049)
    (signed1445 : D 1445 = 1788)
    (signed1455 : D 1455 = 1102)
    : D 30 ≠ 1408 := by
  intro signed30
  have assumptionLine : I.collinear 0 30 1378 :=
    lineFrom C 0 30 1378 30 1408 (by decide) (by decide) signed30 (by decide)
  have signed1438 : D 1438 = 1408 := (E.sums 0 30 1378 assumptionLine).2.1
  have signed1378 : D 1378 = 1408 := (E.sums 0 30 1378 assumptionLine).2.2
  obtain ⟨F0, f0p0, f0p3, f0p367⟩ := cover 0 3 367
  have f0p1862 : I.member F0 1862 :=
    step C F0 3 0 1862 3 1856 (by decide) f0p3 f0p0 (by decide) signed3 (by decide)
  have f0p1855 : I.member F0 1855 :=
    step C F0 367 3 1855 364 2108 (by decide) f0p367 f0p3 (by decide) signed364 (by decide)
  have f0p1808 : I.member F0 1808 :=
    step C F0 1855 1862 1808 5 32 (by decide) f0p1855 f0p1862 (by decide) signed5 (by decide)
  obtain ⟨G0, g0p1808, g0p1790, g0p1811⟩ := cover 1808 1790 1811
  have g0p1445 : I.member G0 1445 :=
    step C G0 1790 1808 1445 9 1842 (by decide) g0p1790 g0p1808 (by decide) signed9 (by decide)
  have g0p6 : I.member G0 6 :=
    step C G0 1811 1790 6 30 1408 (by decide) g0p1811 g0p1790 (by decide) signed30 (by decide)
  have g0p1089 : I.member G0 1089 :=
    step C G0 1445 1811 1089 1455 1102 (by decide) g0p1445 g0p1811 (by decide) signed1455 (by decide)
  have g0p75 : I.member G0 75 :=
    step C G0 1089 1790 75 809 650 (by decide) g0p1089 g0p1790 (by decide) signed809 (by decide)
  have g0p1859 : I.member G0 1859 :=
    step C G0 75 1808 1859 1438 1408 (by decide) g0p75 g0p1808 (by decide) signed1438 (by decide)
  have g0p13 : I.member G0 13 :=
    step C G0 75 1811 13 1426 1788 (by decide) g0p75 g0p1811 (by decide) signed1426 (by decide)
  have g0p0 : I.member G0 0 :=
    step C G0 1859 6 0 1417 1856 (by decide) g0p1859 g0p6 (by decide) signed1417 (by decide)
  have g0p367 : I.member G0 367 :=
    step C G0 13 6 367 16 377 (by decide) g0p13 g0p6 (by decide) signed16 (by decide)
  have g0p1426 : I.member G0 1426 :=
    step C G0 0 1445 1426 1445 1788 (by decide) g0p0 g0p1445 (by decide) signed1445 (by decide)
  have g0p2085 : I.member G0 2085 :=
    step C G0 1426 1790 2085 1444 2049 (by decide) g0p1426 g0p1790 (by decide) signed1444 (by decide)
  have g0p1063 : I.member G0 1063 :=
    step C G0 1426 1089 1063 337 392 (by decide) g0p1426 g0p1089 (by decide) signed337 (by decide)
  have separate0 : F0 ≠ G0 := by
    intro planes
    subst G0
    have u0p1856 : I.member F0 1856 :=
      step C F0 6 3 1856 3 1856 (by decide) g0p6 f0p3 (by decide) signed3 (by decide)
    have u0p84 : I.member F0 84 :=
      step C F0 6 1855 84 1421 1936 (by decide) g0p6 f0p1855 (by decide) signed1421 (by decide)
    have u0p85 : I.member F0 85 :=
      step C F0 13 3 85 10 92 (by decide) g0p13 f0p3 (by decide) signed10 (by decide)
    have u0p4 : I.member F0 4 :=
      step C F0 13 1855 4 1425 1842 (by decide) g0p13 f0p1855 (by decide) signed1425 (by decide)
    have u0p369 : I.member F0 369 :=
      step C F0 1811 1855 369 47 765 (by decide) g0p1811 f0p1855 (by decide) signed47 (by decide)
    have u0p398 : I.member F0 398 :=
      step C F0 1859 1855 398 4 734 (by decide) g0p1859 f0p1855 (by decide) signed4 (by decide)
    have u0p1414 : I.member F0 1414 :=
      step C F0 1859 1862 1414 3 1856 (by decide) g0p1859 f0p1862 (by decide) signed3 (by decide)
    have u0p734 : I.member F0 734 :=
      step C F0 1856 367 734 809 650 (by decide) u0p1856 g0p367 (by decide) signed809 (by decide)
    have u0p2108 : I.member F0 2108 :=
      step C F0 1856 1808 2108 33 393 (by decide) u0p1856 g0p1808 (by decide) signed33 (by decide)
    have u0p1854 : I.member F0 1854 :=
      step C F0 1856 1855 1854 1 0 (by decide) u0p1856 f0p1855 (by decide) signed1 (by decide)
    have u0p1417 : I.member F0 1417 :=
      step C F0 1856 1862 1417 3 1856 (by decide) u0p1856 f0p1862 (by decide) signed3 (by decide)
    have insideAll : inside (I.member F0) joint0Labels :=
      ⟨g0p0, f0p3, g0p367, g0p1808, f0p1855, f0p1862, g0p6, g0p13, g0p75, g0p1063, g0p1089, g0p1426, g0p1445, g0p1790, g0p1811, g0p1859, g0p2085, u0p1856, u0p84, u0p85, u0p4, u0p369, u0p398, u0p1414, u0p734, u0p2108, u0p1854, u0p1417, True.intro⟩
    have bound := cap F0 joint0Labels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line0 : I.collinear 0 367 1808 :=
    Classical.byContradiction fun hn => separate0 (I.uniquePlane F0 G0 0 367 1808 f0p0 f0p367 f0p1808 g0p0 g0p367 g0p1808 hn)
  have signed367 : D 367 = 2136 := (E.sums 0 367 1808 line0).1
  have signed776 : D 776 = 2136 := (E.sums 0 367 1808 line0).2.1
  have signed1390 : D 1390 = 2136 := (E.sums 0 367 1808 line0).2.2
  obtain ⟨Last, lp35, lp29, lp8⟩ := cover 35 29 8
  have lp1804 : I.member Last 1804 :=
    step C Last 29 35 1804 3 1856 (by decide) lp29 lp35 (by decide) signed3 (by decide)
  have lp1 : I.member Last 1 :=
    step C Last 8 35 1 27 32 (by decide) lp8 lp35 (by decide) signed27 (by decide)
  have lp1383 : I.member Last 1383 :=
    step C Last 8 29 1383 30 1408 (by decide) lp8 lp29 (by decide) signed30 (by decide)
  have lp363 : I.member Last 363 :=
    step C Last 1804 8 363 1390 2136 (by decide) lp1804 lp8 (by decide) signed1390 (by decide)
  have lp81 : I.member Last 81 :=
    step C Last 1 29 81 28 108 (by decide) lp1 lp29 (by decide) signed28 (by decide)
  have lp0 : I.member Last 0 :=
    step C Last 363 29 0 337 392 (by decide) lp363 lp29 (by decide) signed337 (by decide)
  have lp243 : I.member Last 243 :=
    step C Last 363 1 243 365 607 (by decide) lp363 lp1 (by decide) signed365 (by decide)
  have lp28 : I.member Last 28 :=
    step C Last 81 363 28 282 472 (by decide) lp81 lp363 (by decide) signed282 (by decide)
  have lp89 : I.member Last 89 :=
    step C Last 0 35 89 35 112 (by decide) lp0 lp35 (by decide) signed35 (by decide)
  have lp735 : I.member Last 735 :=
    step C Last 0 8 735 4 734 (by decide) lp0 lp8 (by decide) signed4 (by decide)
  have lp2 : I.member Last 2 :=
    step C Last 0 1 2 1 0 (by decide) lp0 lp1 (by decide) signed1 (by decide)
  have lp729 : I.member Last 729 :=
    step C Last 0 81 729 81 810 (by decide) lp0 lp81 (by decide) signed81 (by decide)
  have lp1861 : I.member Last 1861 :=
    step C Last 243 29 1861 298 2049 (by decide) lp243 lp29 (by decide) signed298 (by decide)
  have lp731 : I.member Last 731 :=
    step C Last 243 81 731 405 1055 (by decide) lp243 lp81 (by decide) signed405 (by decide)
  have lp11 : I.member Last 11 :=
    step C Last 243 0 11 243 254 (by decide) lp243 lp0 (by decide) signed243 (by decide)
  have lp62 : I.member Last 62 :=
    step C Last 28 35 62 5 32 (by decide) lp28 lp35 (by decide) signed5 (by decide)
  have lp27 : I.member Last 27 :=
    step C Last 28 29 27 1 0 (by decide) lp28 lp29 (by decide) signed1 (by decide)
  have lp278 : I.member Last 278 :=
    step C Last 28 1804 278 1419 2098 (by decide) lp28 lp1804 (by decide) signed1419 (by decide)
  have lp3 : I.member Last 3 :=
    step C Last 28 1 3 27 32 (by decide) lp28 lp1 (by decide) signed27 (by decide)
  have lp83 : I.member Last 83 :=
    step C Last 28 0 83 28 108 (by decide) lp28 lp0 (by decide) signed28 (by decide)
  have lp10 : I.member Last 10 :=
    step C Last 28 243 10 299 281 (by decide) lp28 lp243 (by decide) signed299 (by decide)
  have lp737 : I.member Last 737 :=
    step C Last 89 8 737 81 810 (by decide) lp89 lp8 (by decide) signed81 (by decide)
  have lp249 : I.member Last 249 :=
    step C Last 89 1 249 88 327 (by decide) lp89 lp1 (by decide) signed88 (by decide)
  have lp816 : I.member Last 816 :=
    step C Last 89 81 816 4 734 (by decide) lp89 lp81 (by decide) signed4 (by decide)
  have lp1859 : I.member Last 1859 :=
    step C Last 735 35 1859 784 349 (by decide) lp735 lp35 (by decide) signed784 (by decide)
  have insideAll : inside (I.member Last) terminalLabels :=
    ⟨lp35, lp29, lp8, lp1804, lp1, lp1383, lp363, lp81, lp0, lp243, lp28, lp89, lp735, lp2, lp729, lp1861, lp731, lp11, lp62, lp27, lp278, lp3, lp83, lp10, lp737, lp249, lp816, lp1859, True.intro⟩
  have bound := cap Last terminalLabels (by decide) (allInside insideAll)
  exact (by decide : ¬ (28 ≤ 27)) bound

end D30T1408

namespace D30T1711

private def joint0Labels : List (Fin 2187) :=
  [0, 471, 916, 1148, 1247, 1264, 1346, 1371, 1426, 1445, 1565, 1762, 1872, 1926, 1931, 1932, 2036, 2155, 20, 99, 127, 182, 198, 482, 711, 879, 911, 1128]

private def terminalLabels : List (Fin 2187) :=
  [747, 729, 894, 393, 322, 1994, 587, 2024, 1862, 29, 1798, 72, 772, 1821, 1875, 415, 245, 1, 363, 731, 354, 365, 81, 1132, 10, 2044, 0, 1902]

/-- The original signed rows and the 27-point plane bound exclude the given sum. -/
theorem specimen323_excludes_30_1711 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (signed4 : D 4 = 734)
    (signed9 : D 9 = 1842)
    (signed27 : D 27 = 32)
    (signed28 : D 28 = 108)
    (signed35 : D 35 = 112)
    (signed46 : D 46 = 1788)
    (signed81 : D 81 = 810)
    (signed82 : D 82 = 92)
    (signed83 : D 83 = 108)
    (signed87 : D 87 = 1936)
    (signed100 : D 100 = 1925)
    (signed101 : D 101 = 453)
    (signed250 : D 250 = 2098)
    (signed283 : D 283 = 687)
    (signed297 : D 297 = 999)
    (signed337 : D 337 = 392)
    (signed362 : D 362 = 1095)
    (signed364 : D 364 = 2108)
    (signed729 : D 729 = 810)
    (signed748 : D 748 = 765)
    (signed749 : D 749 = 1102)
    (signed783 : D 783 = 999)
    (signed930 : D 930 = 1621)
    (signed1133 : D 1133 = 349)
    (signed1216 : D 1216 = 972)
    (signed1217 : D 1217 = 1055)
    (signed1255 : D 1255 = 483)
    (signed1417 : D 1417 = 1856)
    (signed1418 : D 1418 = 2108)
    (signed1426 : D 1426 = 1788)
    (signed1427 : D 1427 = 1925)
    (signed1455 : D 1455 = 1102)
    (signed1456 : D 1456 = 650)
    (signed1457 : D 1457 = 1095)
    : D 30 ≠ 1711 := by
  intro signed30
  have assumptionLine : I.collinear 0 30 1771 :=
    lineFrom C 0 30 1771 30 1711 (by decide) (by decide) signed30 (by decide)
  have signed1295 : D 1295 = 1711 := (E.sums 0 30 1771 assumptionLine).2.1
  have signed1265 : D 1265 = 1711 := (E.sums 0 30 1771 assumptionLine).2.2
  obtain ⟨F0, f0p1932, f0p1872, f0p1762⟩ := cover 1932 1872 1762
  have f0p1426 : I.member F0 1426 :=
    step C F0 1872 1932 1426 30 1711 (by decide) f0p1872 f0p1932 (by decide) signed30 (by decide)
  have f0p1264 : I.member F0 1264 :=
    step C F0 1762 1932 1264 100 1925 (by decide) f0p1762 f0p1932 (by decide) signed100 (by decide)
  have f0p1148 : I.member F0 1148 :=
    step C F0 1264 1872 1148 1457 1095 (by decide) f0p1264 f0p1872 (by decide) signed1457 (by decide)
  have f0p2155 : I.member F0 2155 :=
    step C F0 1264 1426 2155 81 810 (by decide) f0p1264 f0p1426 (by decide) signed81 (by decide)
  have f0p2036 : I.member F0 2036 :=
    step C F0 2155 1872 2036 283 687 (by decide) f0p2155 f0p1872 (by decide) signed283 (by decide)
  have f0p1346 : I.member F0 1346 :=
    step C F0 2036 1762 1346 364 2108 (by decide) f0p2036 f0p1762 (by decide) signed364 (by decide)
  have f0p1371 : I.member F0 1371 :=
    step C F0 1346 1426 1371 83 108 (by decide) f0p1346 f0p1426 (by decide) signed83 (by decide)
  have f0p1247 : I.member F0 1247 :=
    step C F0 1346 1264 1247 82 92 (by decide) f0p1346 f0p1264 (by decide) signed82 (by decide)
  have f0p1926 : I.member F0 1926 :=
    step C F0 1247 1932 1926 1417 1856 (by decide) f0p1247 f0p1932 (by decide) signed1417 (by decide)
  have f0p1931 : I.member F0 1931 :=
    step C F0 1926 1872 1931 27 32 (by decide) f0p1926 f0p1872 (by decide) signed27 (by decide)
  have f0p471 : I.member F0 471 :=
    step C F0 1931 1932 471 4 734 (by decide) f0p1931 f0p1932 (by decide) signed4 (by decide)
  have f0p1445 : I.member F0 1445 :=
    step C F0 1931 1148 1445 783 999 (by decide) f0p1931 f0p1148 (by decide) signed783 (by decide)
  have f0p0 : I.member F0 0 :=
    step C F0 1445 1426 0 46 1788 (by decide) f0p1445 f0p1426 (by decide) signed46 (by decide)
  have f0p916 : I.member F0 916 :=
    step C F0 1445 1371 916 101 453 (by decide) f0p1445 f0p1371 (by decide) signed101 (by decide)
  have f0p1565 : I.member F0 1565 :=
    step C F0 916 471 1565 1255 483 (by decide) f0p916 f0p471 (by decide) signed1255 (by decide)
  obtain ⟨G0, g0p1417, g0p1447, g0p1247⟩ := cover 1417 1447 1247
  have g0p182 : I.member G0 182 :=
    step C G0 1447 1417 182 30 1711 (by decide) g0p1447 g0p1417 (by decide) signed30 (by decide)
  have g0p20 : I.member G0 20 :=
    step C G0 1247 1417 20 100 1925 (by decide) g0p1247 g0p1417 (by decide) signed100 (by decide)
  have g0p711 : I.member G0 711 :=
    step C G0 20 1447 711 1457 1095 (by decide) g0p20 g0p1447 (by decide) signed1457 (by decide)
  have g0p911 : I.member G0 911 :=
    step C G0 20 182 911 81 810 (by decide) g0p20 g0p182 (by decide) signed81 (by decide)
  have g0p879 : I.member G0 879 :=
    step C G0 911 1447 879 283 687 (by decide) g0p911 g0p1447 (by decide) signed283 (by decide)
  have g0p99 : I.member G0 99 :=
    step C G0 879 1247 99 364 2108 (by decide) g0p879 g0p1247 (by decide) signed364 (by decide)
  have g0p127 : I.member G0 127 :=
    step C G0 99 182 127 83 108 (by decide) g0p99 g0p182 (by decide) signed83 (by decide)
  have g0p0 : I.member G0 0 :=
    step C G0 99 20 0 82 92 (by decide) g0p99 g0p20 (by decide) signed82 (by decide)
  have g0p1420 : I.member G0 1420 :=
    step C G0 0 1417 1420 1417 1856 (by decide) g0p0 g0p1417 (by decide) signed1417 (by decide)
  have g0p1413 : I.member G0 1413 :=
    step C G0 1420 1447 1413 27 32 (by decide) g0p1420 g0p1447 (by decide) signed27 (by decide)
  have g0p2143 : I.member G0 2143 :=
    step C G0 1413 1417 2143 4 734 (by decide) g0p1413 g0p1417 (by decide) signed4 (by decide)
  have g0p198 : I.member G0 198 :=
    step C G0 1413 711 198 783 999 (by decide) g0p1413 g0p711 (by decide) signed783 (by decide)
  have g0p1762 : I.member G0 1762 :=
    step C G0 198 182 1762 46 1788 (by decide) g0p198 g0p182 (by decide) signed46 (by decide)
  have g0p482 : I.member G0 482 :=
    step C G0 198 127 482 101 453 (by decide) g0p198 g0p127 (by decide) signed101 (by decide)
  have g0p1128 : I.member G0 1128 :=
    step C G0 482 2143 1128 1255 483 (by decide) g0p482 g0p2143 (by decide) signed1255 (by decide)
  have separate0 : F0 ≠ G0 := by
    intro planes
    subst G0
    have insideAll : inside (I.member F0) joint0Labels :=
      ⟨g0p0, f0p471, f0p916, f0p1148, g0p1247, f0p1264, f0p1346, f0p1371, f0p1426, f0p1445, f0p1565, g0p1762, f0p1872, f0p1926, f0p1931, f0p1932, f0p2036, f0p2155, g0p20, g0p99, g0p127, g0p182, g0p198, g0p482, g0p711, g0p879, g0p911, g0p1128, True.intro⟩
    have bound := cap F0 joint0Labels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line0 : I.collinear 0 1247 1762 :=
    Classical.byContradiction fun hn => separate0 (I.uniquePlane F0 G0 0 1247 1762 f0p0 f0p1247 f0p1762 g0p0 g0p1247 g0p1762 hn)
  have signed1247 : D 1247 = 0 := (E.sums 0 1247 1762 line0).1
  obtain ⟨Last, lp747, lp729, lp894⟩ := cover 747 729 894
  have lp393 : I.member Last 393 :=
    step C Last 729 747 393 9 1842 (by decide) lp729 lp747 (by decide) signed9 (by decide)
  have lp322 : I.member Last 322 :=
    step C Last 894 729 322 87 1936 (by decide) lp894 lp729 (by decide) signed87 (by decide)
  have lp1994 : I.member Last 1994 :=
    step C Last 322 747 1994 1247 0 (by decide) lp322 lp747 (by decide) signed1247 (by decide)
  have lp587 : I.member Last 587 :=
    step C Last 322 393 587 101 453 (by decide) lp322 lp393 (by decide) signed101 (by decide)
  have lp2024 : I.member Last 2024 :=
    step C Last 1994 729 2024 1265 1711 (by decide) lp1994 lp729 (by decide) signed1265 (by decide)
  have lp1862 : I.member Last 1862 :=
    step C Last 2024 322 1862 1217 1055 (by decide) lp2024 lp322 (by decide) signed1217 (by decide)
  have lp29 : I.member Last 29 :=
    step C Last 1862 729 29 1133 349 (by decide) lp1862 lp729 (by decide) signed1133 (by decide)
  have lp1798 : I.member Last 1798 :=
    step C Last 1862 393 1798 748 765 (by decide) lp1862 lp393 (by decide) signed748 (by decide)
  have lp72 : I.member Last 72 :=
    step C Last 1798 29 72 1426 1788 (by decide) lp1798 lp29 (by decide) signed1426 (by decide)
  have lp772 : I.member Last 772 :=
    step C Last 72 894 772 930 1621 (by decide) lp72 lp894 (by decide) signed930 (by decide)
  have lp1821 : I.member Last 1821 :=
    step C Last 72 322 1821 250 2098 (by decide) lp72 lp322 (by decide) signed250 (by decide)
  have lp1875 : I.member Last 1875 :=
    step C Last 1821 1798 1875 35 112 (by decide) lp1821 lp1798 (by decide) signed35 (by decide)
  have lp415 : I.member Last 415 :=
    step C Last 1875 1994 415 362 1095 (by decide) lp1875 lp1994 (by decide) signed362 (by decide)
  have lp245 : I.member Last 245 :=
    step C Last 415 2024 245 1427 1925 (by decide) lp415 lp2024 (by decide) signed1427 (by decide)
  have lp1 : I.member Last 1 :=
    step C Last 245 729 1 1216 972 (by decide) lp245 lp729 (by decide) signed1216 (by decide)
  have lp363 : I.member Last 363 :=
    step C Last 245 1862 363 930 1621 (by decide) lp245 lp1862 (by decide) signed930 (by decide)
  have lp731 : I.member Last 731 :=
    step C Last 245 29 731 297 999 (by decide) lp245 lp29 (by decide) signed297 (by decide)
  have lp354 : I.member Last 354 :=
    step C Last 1 747 354 749 1102 (by decide) lp1 lp747 (by decide) signed749 (by decide)
  have lp365 : I.member Last 365 :=
    step C Last 1 1862 365 1418 2108 (by decide) lp1 lp1862 (by decide) signed1418 (by decide)
  have lp81 : I.member Last 81 :=
    step C Last 1 29 81 28 108 (by decide) lp1 lp29 (by decide) signed28 (by decide)
  have lp1132 : I.member Last 1132 :=
    step C Last 1 1821 1132 1456 650 (by decide) lp1 lp1821 (by decide) signed1456 (by decide)
  have lp10 : I.member Last 10 :=
    step C Last 363 729 10 1455 1102 (by decide) lp363 lp729 (by decide) signed1455 (by decide)
  have lp2044 : I.member Last 2044 :=
    step C Last 363 393 2044 30 1711 (by decide) lp363 lp393 (by decide) signed30 (by decide)
  have lp0 : I.member Last 0 :=
    step C Last 363 29 0 337 392 (by decide) lp363 lp29 (by decide) signed337 (by decide)
  have lp1902 : I.member Last 1902 :=
    step C Last 363 1821 1902 729 810 (by decide) lp363 lp1821 (by decide) signed729 (by decide)
  have insideAll : inside (I.member Last) terminalLabels :=
    ⟨lp747, lp729, lp894, lp393, lp322, lp1994, lp587, lp2024, lp1862, lp29, lp1798, lp72, lp772, lp1821, lp1875, lp415, lp245, lp1, lp363, lp731, lp354, lp365, lp81, lp1132, lp10, lp2044, lp0, lp1902, True.intro⟩
  have bound := cap Last terminalLabels (by decide) (allInside insideAll)
  exact (by decide : ¬ (28 ≤ 27)) bound

end D30T1711

namespace D31T911

private def joint0Labels : List (Fin 2187) :=
  [0, 48, 62, 69, 141, 210, 535, 939, 41, 120, 162, 487, 891, 322, 527, 26, 431, 1012, 21, 916, 1182, 365, 261, 187, 490, 742, 750, 1874]

private def terminalLabels : List (Fin 2187) :=
  [1617, 1601, 1589, 1860, 9, 500, 0, 121, 1942, 1843, 1873, 1488, 373, 1894, 467, 1655, 1566, 1920, 562, 1078, 480, 1785, 2014, 1115, 848, 818, 1496, 1356]

/-- The original signed rows and the 27-point plane bound exclude the given sum. -/
theorem specimen323_excludes_31_911 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (signed11 : D 11 = 254)
    (signed15 : D 15 = 255)
    (signed16 : D 16 = 377)
    (signed17 : D 17 = 742)
    (signed29 : D 29 = 392)
    (signed34 : D 34 = 32)
    (signed35 : D 35 = 112)
    (signed47 : D 47 = 765)
    (signed81 : D 81 = 810)
    (signed82 : D 82 = 92)
    (signed87 : D 87 = 1936)
    (signed89 : D 89 = 112)
    (signed101 : D 101 = 453)
    (signed120 : D 120 = 607)
    (signed135 : D 135 = 112)
    (signed245 : D 245 = 607)
    (signed262 : D 262 = 254)
    (signed263 : D 263 = 281)
    (signed282 : D 282 = 472)
    (signed284 : D 284 = 453)
    (signed299 : D 299 = 281)
    (signed362 : D 362 = 1095)
    (signed405 : D 405 = 1055)
    (signed406 : D 406 = 327)
    (signed407 : D 407 = 687)
    (signed731 : D 731 = 972)
    (signed749 : D 749 = 1102)
    (signed785 : D 785 = 765)
    (signed930 : D 930 = 1621)
    (signed931 : D 931 = 2098)
    (signed1131 : D 1131 = 650)
    (signed1133 : D 1133 = 349)
    (signed1215 : D 1215 = 999)
    (signed1217 : D 1217 = 1055)
    (signed1254 : D 1254 = 1925)
    (signed1418 : D 1418 = 2108)
    (signed1425 : D 1425 = 1842)
    (signed1445 : D 1445 = 1788)
    : D 31 ≠ 911 := by
  intro signed31
  have assumptionLine : I.collinear 0 31 970 :=
    lineFrom C 0 31 970 31 911 (by decide) (by decide) signed31 (by decide)
  have signed939 : D 939 = 911 := (E.sums 0 31 970 assumptionLine).2.1
  have signed970 : D 970 = 911 := (E.sums 0 31 970 assumptionLine).2.2
  obtain ⟨F0, f0p210, f0p48, f0p141⟩ := cover 210 48 141
  have f0p939 : I.member F0 939 :=
    step C F0 48 210 939 81 810 (by decide) f0p48 f0p210 (by decide) signed81 (by decide)
  have f0p535 : I.member F0 535 :=
    step C F0 141 48 535 120 607 (by decide) f0p141 f0p48 (by decide) signed120 (by decide)
  have f0p62 : I.member F0 62 :=
    step C F0 535 210 62 407 687 (by decide) f0p535 f0p210 (by decide) signed407 (by decide)
  have f0p69 : I.member F0 69 :=
    step C F0 62 141 69 82 92 (by decide) f0p62 f0p141 (by decide) signed82 (by decide)
  have f0p0 : I.member F0 0 :=
    step C F0 62 939 0 970 911 (by decide) f0p62 f0p939 (by decide) signed970 (by decide)
  obtain ⟨G0, g0p162, g0p0, g0p120⟩ := cover 162 0 120
  have g0p891 : I.member G0 891 :=
    step C G0 0 162 891 81 810 (by decide) g0p0 g0p162 (by decide) signed81 (by decide)
  have g0p487 : I.member G0 487 :=
    step C G0 120 0 487 120 607 (by decide) g0p120 g0p0 (by decide) signed120 (by decide)
  have g0p41 : I.member G0 41 :=
    step C G0 487 162 41 407 687 (by decide) g0p487 g0p162 (by decide) signed407 (by decide)
  have g0p48 : I.member G0 48 :=
    step C G0 41 120 48 82 92 (by decide) g0p41 g0p120 (by decide) signed82 (by decide)
  have g0p69 : I.member G0 69 :=
    step C G0 41 891 69 970 911 (by decide) g0p41 g0p891 (by decide) signed970 (by decide)
  have separate0 : F0 ≠ G0 := by
    intro planes
    subst G0
    have u0p322 : I.member F0 322 :=
      step C F0 41 210 322 101 453 (by decide) g0p41 f0p210 (by decide) signed101 (by decide)
    have u0p527 : I.member F0 527 :=
      step C F0 41 535 527 262 254 (by decide) g0p41 f0p535 (by decide) signed262 (by decide)
    have u0p26 : I.member F0 26 :=
      step C F0 322 62 26 263 281 (by decide) u0p322 f0p62 (by decide) signed263 (by decide)
    have u0p431 : I.member F0 431 :=
      step C F0 322 487 431 282 472 (by decide) u0p322 g0p487 (by decide) signed282 (by decide)
    have u0p1012 : I.member F0 1012 :=
      step C F0 322 891 1012 1418 2108 (by decide) u0p322 g0p891 (by decide) signed1418 (by decide)
    have u0p21 : I.member F0 21 :=
      step C F0 26 48 21 34 32 (by decide) u0p26 g0p48 (by decide) signed34 (by decide)
    have u0p916 : I.member F0 916 :=
      step C F0 431 26 916 405 1055 (by decide) u0p431 u0p26 (by decide) signed405 (by decide)
    have u0p1182 : I.member F0 1182 :=
      step C F0 1012 487 1182 1254 1925 (by decide) u0p1012 g0p487 (by decide) signed1254 (by decide)
    have u0p365 : I.member F0 365 :=
      step C F0 1012 527 365 1217 1055 (by decide) u0p1012 u0p527 (by decide) signed1217 (by decide)
    have u0p261 : I.member F0 261 :=
      step C F0 21 0 261 15 255 (by decide) u0p21 g0p0 (by decide) signed15 (by decide)
    have u0p187 : I.member F0 187 :=
      step C F0 21 210 187 135 112 (by decide) u0p21 f0p210 (by decide) signed135 (by decide)
    have u0p490 : I.member F0 490 :=
      step C F0 21 535 490 299 281 (by decide) u0p21 f0p535 (by decide) signed299 (by decide)
    have u0p742 : I.member F0 742 :=
      step C F0 21 41 742 47 765 (by decide) u0p21 g0p41 (by decide) signed47 (by decide)
    have u0p750 : I.member F0 750 :=
      step C F0 916 939 750 35 112 (by decide) u0p916 f0p939 (by decide) signed35 (by decide)
    have u0p1874 : I.member F0 1874 :=
      step C F0 1182 141 1874 1131 650 (by decide) u0p1182 f0p141 (by decide) signed1131 (by decide)
    have insideAll : inside (I.member F0) joint0Labels :=
      ⟨g0p0, g0p48, f0p62, g0p69, f0p141, f0p210, f0p535, f0p939, g0p41, g0p120, g0p162, g0p487, g0p891, u0p322, u0p527, u0p26, u0p431, u0p1012, u0p21, u0p916, u0p1182, u0p365, u0p261, u0p187, u0p490, u0p742, u0p750, u0p1874, True.intro⟩
    have bound := cap F0 joint0Labels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line0 : I.collinear 0 48 69 :=
    Classical.byContradiction fun hn => separate0 (I.uniquePlane F0 G0 0 48 69 f0p0 f0p48 f0p69 g0p0 g0p48 g0p69 hn)
  have signed48 : D 48 = 0 := (E.sums 0 48 69 line0).1
  obtain ⟨Last, lp1617, lp1601, lp1589⟩ := cover 1617 1601 1589
  have lp1860 : I.member Last 1860 :=
    step C Last 1601 1617 1860 11 254 (by decide) lp1601 lp1617 (by decide) signed11 (by decide)
  have lp9 : I.member Last 9 :=
    step C Last 1589 1617 9 31 911 (by decide) lp1589 lp1617 (by decide) signed31 (by decide)
  have lp500 : I.member Last 500 :=
    step C Last 9 1601 500 931 2098 (by decide) lp9 lp1601 (by decide) signed931 (by decide)
  have lp0 : I.member Last 0 :=
    step C Last 9 1860 0 1425 1842 (by decide) lp9 lp1860 (by decide) signed1425 (by decide)
  have lp121 : I.member Last 121 :=
    step C Last 0 1617 121 930 1621 (by decide) lp0 lp1617 (by decide) signed930 (by decide)
  have lp1942 : I.member Last 1942 :=
    step C Last 121 1589 1942 749 1102 (by decide) lp121 lp1589 (by decide) signed749 (by decide)
  have lp1843 : I.member Last 1843 :=
    step C Last 1942 1860 1843 82 92 (by decide) lp1942 lp1860 (by decide) signed82 (by decide)
  have lp1873 : I.member Last 1873 :=
    step C Last 1843 1601 1873 245 607 (by decide) lp1843 lp1601 (by decide) signed245 (by decide)
  have lp1488 : I.member Last 1488 :=
    step C Last 1843 1589 1488 284 453 (by decide) lp1843 lp1589 (by decide) signed284 (by decide)
  have lp373 : I.member Last 373 :=
    step C Last 1843 9 373 1418 2108 (by decide) lp1843 lp9 (by decide) signed1418 (by decide)
  have lp1894 : I.member Last 1894 :=
    step C Last 1873 1942 1894 48 0 (by decide) lp1873 lp1942 (by decide) signed48 (by decide)
  have lp467 : I.member Last 467 :=
    step C Last 373 1873 467 930 1621 (by decide) lp373 lp1873 (by decide) signed930 (by decide)
  have lp1655 : I.member Last 1655 :=
    step C Last 1894 1488 1655 406 327 (by decide) lp1894 lp1488 (by decide) signed406 (by decide)
  have lp1566 : I.member Last 1566 :=
    step C Last 1655 1601 1566 135 112 (by decide) lp1655 lp1601 (by decide) signed135 (by decide)
  have lp1920 : I.member Last 1920 :=
    step C Last 1566 1589 1920 16 377 (by decide) lp1566 lp1589 (by decide) signed16 (by decide)
  have lp562 : I.member Last 562 :=
    step C Last 1566 500 562 1445 1788 (by decide) lp1566 lp500 (by decide) signed1445 (by decide)
  have lp1078 : I.member Last 1078 :=
    step C Last 1566 1488 1078 87 1936 (by decide) lp1566 lp1488 (by decide) signed87 (by decide)
  have lp480 : I.member Last 480 :=
    step C Last 1920 1942 480 17 742 (by decide) lp1920 lp1942 (by decide) signed17 (by decide)
  have lp1785 : I.member Last 1785 :=
    step C Last 1920 1843 1785 89 112 (by decide) lp1920 lp1843 (by decide) signed89 (by decide)
  have lp2014 : I.member Last 2014 :=
    step C Last 1920 1894 2014 29 392 (by decide) lp1920 lp1894 (by decide) signed29 (by decide)
  have lp1115 : I.member Last 1115 :=
    step C Last 1078 1860 1115 785 765 (by decide) lp1078 lp1860 (by decide) signed785 (by decide)
  have lp848 : I.member Last 848 :=
    step C Last 480 121 848 362 1095 (by decide) lp480 lp121 (by decide) signed362 (by decide)
  have lp818 : I.member Last 818 :=
    step C Last 1115 1601 818 1215 999 (by decide) lp1115 lp1601 (by decide) signed1215 (by decide)
  have lp1496 : I.member Last 1496 :=
    step C Last 1115 9 1496 1133 349 (by decide) lp1115 lp9 (by decide) signed1133 (by decide)
  have lp1356 : I.member Last 1356 :=
    step C Last 1115 1843 1356 731 972 (by decide) lp1115 lp1843 (by decide) signed731 (by decide)
  have insideAll : inside (I.member Last) terminalLabels :=
    ⟨lp1617, lp1601, lp1589, lp1860, lp9, lp500, lp0, lp121, lp1942, lp1843, lp1873, lp1488, lp373, lp1894, lp467, lp1655, lp1566, lp1920, lp562, lp1078, lp480, lp1785, lp2014, lp1115, lp848, lp818, lp1496, lp1356, True.intro⟩
  have bound := cap Last terminalLabels (by decide) (allInside insideAll)
  exact (by decide : ¬ (28 ≤ 27)) bound

end D31T911

namespace D31T1114

private def joint0Labels : List (Fin 2187) :=
  [0, 55, 337, 387, 763, 781, 1389, 1799, 1804, 7, 29, 34, 47, 363, 748, 764, 863, 1081, 334, 392, 42, 43, 958, 35, 276, 115, 700, 723]

private def joint1Labels : List (Fin 2187) :=
  [0, 425, 482, 491, 1557, 1619, 6, 118, 124, 1226, 1586, 1614, 1803, 1859, 1866, 1871, 1893, 1939, 1943, 4, 1272, 1919, 1560, 1598, 1562, 879, 730, 31]

private def joint2Labels : List (Fin 2187) :=
  [0, 33, 360, 391, 955, 1443, 2146, 31, 55, 273, 301, 337, 356, 357, 393, 749, 755, 961, 1083, 2178, 58, 1107, 39, 414, 714, 57, 720, 1976]

private def terminalLabels : List (Fin 2187) :=
  [1523, 1468, 1499, 1805, 1859, 364, 236, 1861, 1741, 0, 242, 1821, 6, 1432, 1825, 1769, 1132, 333, 1459, 326, 1383, 1213, 1541, 1, 1099, 1527, 1416, 54]

/-- The original signed rows and the 27-point plane bound exclude the given sum. -/
theorem specimen323_excludes_31_1114 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (signed4 : D 4 = 734)
    (signed5 : D 5 = 32)
    (signed9 : D 9 = 1842)
    (signed10 : D 10 = 92)
    (signed16 : D 16 = 377)
    (signed17 : D 17 = 742)
    (signed27 : D 27 = 32)
    (signed29 : D 29 = 392)
    (signed33 : D 33 = 393)
    (signed35 : D 35 = 112)
    (signed46 : D 46 = 1788)
    (signed47 : D 47 = 765)
    (signed83 : D 83 = 108)
    (signed249 : D 249 = 255)
    (signed250 : D 250 = 2098)
    (signed336 : D 336 = 393)
    (signed337 : D 337 = 392)
    (signed360 : D 360 = 393)
    (signed361 : D 361 = 377)
    (signed365 : D 365 = 607)
    (signed729 : D 729 = 810)
    (signed730 : D 730 = 734)
    (signed736 : D 736 = 1095)
    (signed737 : D 737 = 742)
    (signed747 : D 747 = 742)
    (signed749 : D 749 = 1102)
    (signed807 : D 807 = 2108)
    (signed808 : D 808 = 1621)
    (signed809 : D 809 = 650)
    (signed1132 : D 1132 = 483)
    (signed1416 : D 1416 = 1842)
    (signed1417 : D 1417 = 1856)
    (signed1418 : D 1418 = 2108)
    (signed1419 : D 1419 = 2098)
    (signed1420 : D 1420 = 1856)
    (signed1425 : D 1425 = 1842)
    (signed1427 : D 1427 = 1925)
    (signed1443 : D 1443 = 349)
    (signed1444 : D 1444 = 2049)
    (signed1456 : D 1456 = 650)
    : D 31 ≠ 1114 := by
  intro signed31
  have assumptionLine : I.collinear 0 31 1083 :=
    lineFrom C 0 31 1083 31 1114 (by decide) (by decide) signed31 (by decide)
  have signed1055 : D 1055 = 1114 := (E.sums 0 31 1083 assumptionLine).2.1
  have signed1083 : D 1083 = 1114 := (E.sums 0 31 1083 assumptionLine).2.2
  obtain ⟨F0, f0p387, f0p337, f0p0⟩ := cover 387 337 0
  have f0p1389 : I.member F0 1389 :=
    step C F0 337 387 1389 31 1114 (by decide) f0p337 f0p387 (by decide) signed31 (by decide)
  have f0p55 : I.member F0 55 :=
    step C F0 0 337 55 337 392 (by decide) f0p0 f0p337 (by decide) signed337 (by decide)
  have f0p781 : I.member F0 781 :=
    step C F0 55 1389 781 1418 2108 (by decide) f0p55 f0p1389 (by decide) signed1418 (by decide)
  have f0p763 : I.member F0 763 :=
    step C F0 781 337 763 1416 1842 (by decide) f0p781 f0p337 (by decide) signed1416 (by decide)
  have f0p1804 : I.member F0 1804 :=
    step C F0 763 387 1804 1456 650 (by decide) f0p763 f0p387 (by decide) signed1456 (by decide)
  have f0p1799 : I.member F0 1799 :=
    step C F0 1804 337 1799 747 742 (by decide) f0p1804 f0p337 (by decide) signed747 (by decide)
  obtain ⟨G0, g0p47, g0p34, g0p7⟩ := cover 47 34 7
  have g0p781 : I.member G0 781 :=
    step C G0 34 47 781 17 742 (by decide) g0p34 g0p47 (by decide) signed17 (by decide)
  have g0p0 : I.member G0 0 :=
    step C G0 7 34 0 27 32 (by decide) g0p7 g0p34 (by decide) signed27 (by decide)
  have g0p748 : I.member G0 748 :=
    step C G0 0 47 748 47 765 (by decide) g0p0 g0p47 (by decide) signed47 (by decide)
  have g0p1081 : I.member G0 1081 :=
    step C G0 748 781 1081 33 393 (by decide) g0p748 g0p781 (by decide) signed33 (by decide)
  have g0p29 : I.member G0 29 :=
    step C G0 1081 7 29 1083 1114 (by decide) g0p1081 g0p7 (by decide) signed1083 (by decide)
  have g0p1799 : I.member G0 1799 :=
    step C G0 29 47 1799 9 1842 (by decide) g0p29 g0p47 (by decide) signed9 (by decide)
  have g0p764 : I.member G0 764 :=
    step C G0 29 34 764 4 734 (by decide) g0p29 g0p34 (by decide) signed4 (by decide)
  have g0p363 : I.member G0 363 :=
    step C G0 29 0 363 29 392 (by decide) g0p29 g0p0 (by decide) signed29 (by decide)
  have g0p863 : I.member G0 863 :=
    step C G0 764 781 863 10 92 (by decide) g0p764 g0p781 (by decide) signed10 (by decide)
  have separate0 : F0 ≠ G0 := by
    intro planes
    subst G0
    have u0p334 : I.member F0 334 :=
      step C F0 7 55 334 33 393 (by decide) g0p7 f0p55 (by decide) signed33 (by decide)
    have u0p392 : I.member F0 392 :=
      step C F0 29 55 392 29 392 (by decide) g0p29 f0p55 (by decide) signed29 (by decide)
    have u0p42 : I.member F0 42 :=
      step C F0 29 387 42 361 377 (by decide) g0p29 f0p387 (by decide) signed361 (by decide)
    have u0p43 : I.member F0 43 :=
      step C F0 29 763 43 737 742 (by decide) g0p29 f0p763 (by decide) signed737 (by decide)
    have u0p958 : I.member F0 958 :=
      step C F0 29 1389 958 1444 2049 (by decide) g0p29 f0p1389 (by decide) signed1444 (by decide)
    have u0p35 : I.member F0 35 :=
      step C F0 29 1804 35 1420 1856 (by decide) g0p29 f0p1804 (by decide) signed1420 (by decide)
    have u0p276 : I.member F0 276 :=
      step C F0 34 387 276 365 607 (by decide) g0p34 f0p387 (by decide) signed365 (by decide)
    have u0p115 : I.member F0 115 :=
      step C F0 34 763 115 729 810 (by decide) g0p34 f0p763 (by decide) signed729 (by decide)
    have u0p700 : I.member F0 700 :=
      step C F0 363 337 700 29 392 (by decide) g0p363 f0p337 (by decide) signed29 (by decide)
    have u0p723 : I.member F0 723 :=
      step C F0 363 387 723 33 393 (by decide) g0p363 f0p387 (by decide) signed33 (by decide)
    have insideAll : inside (I.member F0) joint0Labels :=
      ⟨g0p0, f0p55, f0p337, f0p387, f0p763, g0p781, f0p1389, g0p1799, f0p1804, g0p7, g0p29, g0p34, g0p47, g0p363, g0p748, g0p764, g0p863, g0p1081, u0p334, u0p392, u0p42, u0p43, u0p958, u0p35, u0p276, u0p115, u0p700, u0p723, True.intro⟩
    have bound := cap F0 joint0Labels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line0 : I.collinear 0 781 1799 :=
    Classical.byContradiction fun hn => separate0 (I.uniquePlane F0 G0 0 781 1799 f0p0 f0p781 f0p1799 g0p0 g0p781 g0p1799 hn)
  obtain ⟨F1, f1p491, f1p0, f1p425⟩ := cover 491 0 425
  have f1p1619 : I.member F1 1619 :=
    step C F1 0 491 1619 250 2098 (by decide) f1p0 f1p491 (by decide) signed250 (by decide)
  have f1p482 : I.member F1 482 :=
    step C F1 425 491 482 336 393 (by decide) f1p425 f1p491 (by decide) signed336 (by decide)
  have f1p1557 : I.member F1 1557 :=
    step C F1 1619 425 1557 1083 1114 (by decide) f1p1619 f1p425 (by decide) signed1083 (by decide)
  obtain ⟨G1, g1p1557, g1p1586, g1p1614⟩ := cover 1557 1586 1614
  have g1p1893 : I.member G1 1893 :=
    step C G1 1586 1557 1893 29 392 (by decide) g1p1586 g1p1557 (by decide) signed29 (by decide)
  have g1p1866 : I.member G1 1866 :=
    step C G1 1614 1557 1866 33 393 (by decide) g1p1614 g1p1557 (by decide) signed33 (by decide)
  have g1p482 : I.member G1 482 :=
    step C G1 1614 1586 482 31 1114 (by decide) g1p1614 g1p1586 (by decide) signed31 (by decide)
  have g1p1871 : I.member G1 1871 :=
    step C G1 1866 1893 1871 27 32 (by decide) g1p1866 g1p1893 (by decide) signed27 (by decide)
  have g1p1859 : I.member G1 1859 :=
    step C G1 1871 1614 1859 365 607 (by decide) g1p1871 g1p1614 (by decide) signed365 (by decide)
  have g1p118 : I.member G1 118 :=
    step C G1 1871 482 118 807 2108 (by decide) g1p1871 g1p482 (by decide) signed807 (by decide)
  have g1p1939 : I.member G1 1939 :=
    step C G1 118 1586 1939 749 1102 (by decide) g1p118 g1p1586 (by decide) signed749 (by decide)
  have g1p6 : I.member G1 6 :=
    step C G1 118 1614 6 808 1621 (by decide) g1p118 g1p1614 (by decide) signed808 (by decide)
  have g1p124 : I.member G1 124 :=
    step C G1 118 1866 124 1420 1856 (by decide) g1p118 g1p1866 (by decide) signed1420 (by decide)
  have g1p1226 : I.member G1 1226 :=
    step C G1 1939 1893 1226 46 1788 (by decide) g1p1939 g1p1893 (by decide) signed46 (by decide)
  have g1p1943 : I.member G1 1943 :=
    step C G1 1939 482 1943 730 734 (by decide) g1p1939 g1p482 (by decide) signed730 (by decide)
  have g1p1803 : I.member G1 1803 :=
    step C G1 1939 1859 1803 83 108 (by decide) g1p1939 g1p1859 (by decide) signed83 (by decide)
  have g1p0 : I.member G1 0 :=
    step C G1 6 1859 0 1417 1856 (by decide) g1p6 g1p1859 (by decide) signed1417 (by decide)
  have separate1 : F1 ≠ G1 := by
    intro planes
    subst G1
    have u1p4 : I.member F1 4 :=
      step C F1 124 491 4 365 607 (by decide) g1p124 f1p491 (by decide) signed365 (by decide)
    have u1p1272 : I.member F1 1272 :=
      step C F1 1586 491 1272 1443 349 (by decide) g1p1586 f1p491 (by decide) signed1443 (by decide)
    have u1p1919 : I.member F1 1919 :=
      step C F1 1586 1619 1919 33 393 (by decide) g1p1586 f1p1619 (by decide) signed33 (by decide)
    have u1p1560 : I.member F1 1560 :=
      step C F1 1614 1619 1560 5 32 (by decide) g1p1614 f1p1619 (by decide) signed5 (by decide)
    have u1p1598 : I.member F1 1598 :=
      step C F1 1859 1619 1598 249 255 (by decide) g1p1859 f1p1619 (by decide) signed249 (by decide)
    have u1p1562 : I.member F1 1562 :=
      step C F1 1871 1619 1562 360 393 (by decide) g1p1871 f1p1619 (by decide) signed360 (by decide)
    have u1p879 : I.member F1 879 :=
      step C F1 1893 425 879 809 650 (by decide) g1p1893 f1p425 (by decide) signed809 (by decide)
    have u1p730 : I.member F1 730 :=
      step C F1 4 0 730 4 734 (by decide) u1p4 g1p0 (by decide) signed4 (by decide)
    have u1p31 : I.member F1 31 :=
      step C F1 4 6 31 5 32 (by decide) u1p4 g1p6 (by decide) signed5 (by decide)
    have insideAll : inside (I.member F1) joint1Labels :=
      ⟨g1p0, f1p425, g1p482, f1p491, g1p1557, f1p1619, g1p6, g1p118, g1p124, g1p1226, g1p1586, g1p1614, g1p1803, g1p1859, g1p1866, g1p1871, g1p1893, g1p1939, g1p1943, u1p4, u1p1272, u1p1919, u1p1560, u1p1598, u1p1562, u1p879, u1p730, u1p31, True.intro⟩
    have bound := cap F1 joint1Labels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line1 : I.collinear 0 482 1557 :=
    Classical.byContradiction fun hn => separate1 (I.uniquePlane F1 G1 0 482 1557 f1p0 f1p482 f1p1557 g1p0 g1p482 g1p1557 hn)
  obtain ⟨F2, f2p360, f2p391, f2p33⟩ := cover 360 391 33
  have f2p1443 : I.member F2 1443 :=
    step C F2 391 360 1443 31 1114 (by decide) f2p391 f2p360 (by decide) signed31 (by decide)
  have f2p0 : I.member F2 0 :=
    step C F2 33 360 0 336 393 (by decide) f2p33 f2p360 (by decide) signed336 (by decide)
  have f2p955 : I.member F2 955 :=
    step C F2 1443 33 955 1419 2098 (by decide) f2p1443 f2p33 (by decide) signed1419 (by decide)
  have f2p2146 : I.member F2 2146 :=
    step C F2 0 1443 2146 1443 349 (by decide) f2p0 f2p1443 (by decide) signed1443 (by decide)
  obtain ⟨G2, g2p55, g2p0, g2p31⟩ := cover 55 0 31
  have g2p337 : I.member G2 337 :=
    step C G2 0 55 337 29 392 (by decide) g2p0 g2p55 (by decide) signed29 (by decide)
  have g2p391 : I.member G2 391 :=
    step C G2 31 55 391 33 393 (by decide) g2p31 g2p55 (by decide) signed33 (by decide)
  have g2p1083 : I.member G2 1083 :=
    step C G2 31 0 1083 31 1114 (by decide) g2p31 g2p0 (by decide) signed31 (by decide)
  have g2p393 : I.member G2 393 :=
    step C G2 391 337 393 27 32 (by decide) g2p391 g2p337 (by decide) signed27 (by decide)
  have g2p273 : I.member G2 273 :=
    step C G2 393 31 273 365 607 (by decide) g2p393 g2p31 (by decide) signed365 (by decide)
  have g2p749 : I.member G2 749 :=
    step C G2 393 1083 749 807 2108 (by decide) g2p393 g2p1083 (by decide) signed807 (by decide)
  have g2p356 : I.member G2 356 :=
    step C G2 749 0 356 749 1102 (by decide) g2p749 g2p0 (by decide) signed749 (by decide)
  have g2p961 : I.member G2 961 :=
    step C G2 749 31 961 808 1621 (by decide) g2p749 g2p31 (by decide) signed808 (by decide)
  have g2p755 : I.member G2 755 :=
    step C G2 749 391 755 1420 1856 (by decide) g2p749 g2p391 (by decide) signed1420 (by decide)
  have g2p2178 : I.member G2 2178 :=
    step C G2 356 337 2178 46 1788 (by decide) g2p356 g2p337 (by decide) signed46 (by decide)
  have g2p357 : I.member G2 357 :=
    step C G2 356 1083 357 730 734 (by decide) g2p356 g2p1083 (by decide) signed730 (by decide)
  have g2p301 : I.member G2 301 :=
    step C G2 356 273 301 83 108 (by decide) g2p356 g2p273 (by decide) signed83 (by decide)
  have g2p955 : I.member G2 955 :=
    step C G2 961 273 955 1417 1856 (by decide) g2p961 g2p273 (by decide) signed1417 (by decide)
  have separate2 : F2 ≠ G2 := by
    intro planes
    subst G2
    have u2p58 : I.member F2 58 :=
      step C F2 31 33 58 5 32 (by decide) g2p31 f2p33 (by decide) signed5 (by decide)
    have u2p1107 : I.member F2 1107 :=
      step C F2 55 33 1107 31 1114 (by decide) g2p55 f2p33 (by decide) signed31 (by decide)
    have u2p39 : I.member F2 39 :=
      step C F2 273 33 39 249 255 (by decide) g2p273 f2p33 (by decide) signed249 (by decide)
    have u2p414 : I.member F2 414 :=
      step C F2 337 360 414 35 112 (by decide) g2p337 f2p360 (by decide) signed35 (by decide)
    have u2p714 : I.member F2 714 :=
      step C F2 356 360 714 16 377 (by decide) g2p356 f2p360 (by decide) signed16 (by decide)
    have u2p57 : I.member F2 57 :=
      step C F2 393 33 57 360 393 (by decide) g2p393 f2p33 (by decide) signed360 (by decide)
    have u2p720 : I.member F2 720 :=
      step C F2 393 360 720 33 393 (by decide) g2p393 f2p360 (by decide) signed33 (by decide)
    have u2p1976 : I.member F2 1976 :=
      step C F2 749 2146 1976 1427 1925 (by decide) g2p749 f2p2146 (by decide) signed1427 (by decide)
    have insideAll : inside (I.member F2) joint2Labels :=
      ⟨g2p0, f2p33, f2p360, g2p391, g2p955, f2p1443, f2p2146, g2p31, g2p55, g2p273, g2p301, g2p337, g2p356, g2p357, g2p393, g2p749, g2p755, g2p961, g2p1083, g2p2178, u2p58, u2p1107, u2p39, u2p414, u2p714, u2p57, u2p720, u2p1976, True.intro⟩
    have bound := cap F2 joint2Labels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line2 : I.collinear 0 391 955 :=
    Classical.byContradiction fun hn => separate2 (I.uniquePlane F2 G2 0 391 955 f2p0 f2p391 f2p955 g2p0 g2p391 g2p955 hn)
  have signed781 : D 781 = 354 := (E.sums 0 781 1799 line0).1
  have signed1126 : D 1126 = 354 := (E.sums 0 781 1799 line0).2.1
  have signed1399 : D 1399 = 354 := (E.sums 0 781 1799 line0).2.2
  have signed482 : D 482 = 1769 := (E.sums 0 482 1557 line1).1
  have signed1112 : D 1112 = 1769 := (E.sums 0 482 1557 line1).2.1
  have signed900 : D 900 = 1769 := (E.sums 0 482 1557 line1).2.2
  have signed391 : D 391 = 1022 := (E.sums 0 391 955 line2).1
  have signed1302 : D 1302 = 1022 := (E.sums 0 391 955 line2).2.1
  have signed955 : D 955 = 1022 := (E.sums 0 391 955 line2).2.2
  obtain ⟨Last, lp1523, lp1468, lp1499⟩ := cover 1523 1468 1499
  have lp1805 : I.member Last 1805 :=
    step C Last 1468 1523 1805 29 392 (by decide) lp1468 lp1523 (by decide) signed29 (by decide)
  have lp1859 : I.member Last 1859 :=
    step C Last 1499 1523 1859 33 393 (by decide) lp1499 lp1523 (by decide) signed33 (by decide)
  have lp364 : I.member Last 364 :=
    step C Last 1499 1468 364 31 1114 (by decide) lp1499 lp1468 (by decide) signed31 (by decide)
  have lp236 : I.member Last 236 :=
    step C Last 1859 1468 236 391 1022 (by decide) lp1859 lp1468 (by decide) signed391 (by decide)
  have lp1861 : I.member Last 1861 :=
    step C Last 1859 1805 1861 27 32 (by decide) lp1859 lp1805 (by decide) signed27 (by decide)
  have lp1741 : I.member Last 1741 :=
    step C Last 1861 1499 1741 365 607 (by decide) lp1861 lp1499 (by decide) signed365 (by decide)
  have lp0 : I.member Last 0 :=
    step C Last 1861 364 0 807 2108 (by decide) lp1861 lp364 (by decide) signed807 (by decide)
  have lp242 : I.member Last 242 :=
    step C Last 1741 236 242 1420 1856 (by decide) lp1741 lp236 (by decide) signed1420 (by decide)
  have lp1821 : I.member Last 1821 :=
    step C Last 0 1468 1821 749 1102 (by decide) lp0 lp1468 (by decide) signed749 (by decide)
  have lp6 : I.member Last 6 :=
    step C Last 0 1859 6 1420 1856 (by decide) lp0 lp1859 (by decide) signed1420 (by decide)
  have lp1432 : I.member Last 1432 :=
    step C Last 1821 1805 1432 46 1788 (by decide) lp1821 lp1805 (by decide) signed46 (by decide)
  have lp1825 : I.member Last 1825 :=
    step C Last 1821 364 1825 730 734 (by decide) lp1821 lp364 (by decide) signed730 (by decide)
  have lp1769 : I.member Last 1769 :=
    step C Last 1821 1741 1769 83 108 (by decide) lp1821 lp1741 (by decide) signed83 (by decide)
  have lp1132 : I.member Last 1132 :=
    step C Last 6 1523 1132 781 354 (by decide) lp6 lp1523 (by decide) signed781 (by decide)
  have lp333 : I.member Last 333 :=
    step C Last 1432 1859 333 1399 354 (by decide) lp1432 lp1859 (by decide) signed1399 (by decide)
  have lp1459 : I.member Last 1459 :=
    step C Last 1132 1468 1459 1425 1842 (by decide) lp1132 lp1468 (by decide) signed1425 (by decide)
  have lp326 : I.member Last 326 :=
    step C Last 1132 1499 326 1456 650 (by decide) lp1132 lp1499 (by decide) signed1456 (by decide)
  have lp1383 : I.member Last 1383 :=
    step C Last 1132 1859 1383 736 1095 (by decide) lp1132 lp1859 (by decide) signed736 (by decide)
  have lp1213 : I.member Last 1213 :=
    step C Last 1132 1861 1213 729 810 (by decide) lp1132 lp1861 (by decide) signed729 (by decide)
  have lp1541 : I.member Last 1541 :=
    step C Last 1132 0 1541 1132 483 (by decide) lp1132 lp0 (by decide) signed1132 (by decide)
  have lp1 : I.member Last 1 :=
    step C Last 1132 1821 1 809 650 (by decide) lp1132 lp1821 (by decide) signed809 (by decide)
  have lp1099 : I.member Last 1099 :=
    step C Last 1132 1432 1099 336 393 (by decide) lp1132 lp1432 (by decide) signed336 (by decide)
  have lp1527 : I.member Last 1527 :=
    step C Last 333 1468 1527 1055 1114 (by decide) lp333 lp1468 (by decide) signed1055 (by decide)
  have lp1416 : I.member Last 1416 :=
    step C Last 333 364 1416 31 1114 (by decide) lp333 lp364 (by decide) signed31 (by decide)
  have lp54 : I.member Last 54 :=
    step C Last 333 6 54 336 393 (by decide) lp333 lp6 (by decide) signed336 (by decide)
  have insideAll : inside (I.member Last) terminalLabels :=
    ⟨lp1523, lp1468, lp1499, lp1805, lp1859, lp364, lp236, lp1861, lp1741, lp0, lp242, lp1821, lp6, lp1432, lp1825, lp1769, lp1132, lp333, lp1459, lp326, lp1383, lp1213, lp1541, lp1, lp1099, lp1527, lp1416, lp54, True.intro⟩
  have bound := cap Last terminalLabels (by decide) (allInside insideAll)
  exact (by decide : ¬ (28 ≤ 27)) bound

end D31T1114

end W102.NonzeroFirstHundred

#print axioms W102.NonzeroFirstHundred.D30T405.specimen323_excludes_30_405
#print axioms W102.NonzeroFirstHundred.D30T1408.specimen323_excludes_30_1408
#print axioms W102.NonzeroFirstHundred.D30T1711.specimen323_excludes_30_1711
#print axioms W102.NonzeroFirstHundred.D31T911.specimen323_excludes_31_911
#print axioms W102.NonzeroFirstHundred.D31T1114.specimen323_excludes_31_1114
