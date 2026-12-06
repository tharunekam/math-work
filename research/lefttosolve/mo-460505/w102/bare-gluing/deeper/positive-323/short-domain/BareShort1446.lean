import SignedThirdExclusion

namespace W102.Short1446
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

private def joinedLabels : List (Fin 2187) :=
  [1437, 1446, 1326, 1084, 1830, 0, 48, 47, 774, 748, 1434, 31, 130, 1589, 1063, 1357, 1299, 1304, 1284, 1066, 2175, 962, 1440, 708, 1442, 1286, 749, 842]

private def finalLabels : List (Fin 2187) :=
  [0, 16, 28, 361, 83, 1091, 365, 245, 2, 27, 1860, 730, 1, 736, 735, 731, 10, 5, 29, 9, 82, 729, 363, 4, 244, 746, 3, 243]

/-- The original signed rows of specimen 323 exclude the affine direction
1446. The geometric premises are the ternary signed completion rule, uniqueness
of a plane through a noncollinear triple, coverage of triples, and 27-point
plane capacity. Two separate 28-point contradictions are exhibited. -/
theorem specimen323_nonshort_1446 {Plane : Type} (I : Incidence (Fin 2187) Plane)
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
    (signed17 : D 17 = 742)
    (signed27 : D 27 = 32)
    (signed28 : D 28 = 108)
    (signed29 : D 29 = 392)
    (signed35 : D 35 = 112)
    (signed47 : D 47 = 765)
    (signed81 : D 81 = 810)
    (signed120 : D 120 = 607)
    (signed243 : D 243 = 254)
    (signed245 : D 245 = 607)
    (signed282 : D 282 = 472)
    (signed283 : D 283 = 687)
    (signed298 : D 298 = 2049)
    (signed299 : D 299 = 281)
    (signed337 : D 337 = 392)
    (signed356 : D 356 = 1102)
    (signed361 : D 361 = 377)
    (signed362 : D 362 = 1095)
    (signed364 : D 364 = 2108)
    (signed365 : D 365 = 607)
    (signed405 : D 405 = 1055)
    (signed730 : D 730 = 734)
    (signed731 : D 731 = 972)
    (signed783 : D 783 = 999)
    (signed809 : D 809 = 650)
    (signed892 : D 892 = 483)
    (signed1132 : D 1132 = 483)
    (signed1216 : D 1216 = 972)
    (signed1254 : D 1254 = 1925)
    (signed1256 : D 1256 = 1936)
    (signed1418 : D 1418 = 2108)
    (signed1420 : D 1420 = 1856)
    (signed1457 : D 1457 = 1095)
    : D 1446 ≠ 0 := by
  intro signed1446
  obtain ⟨F, f1437, f1446, f1326⟩ := cover 1437 1446 1326
  have f48 : I.member F 48 :=
    step C F 1446 1437 48 9 1842 (by decide) f1446 f1437 (by decide) signed9 (by decide)
  have f1084 : I.member F 1084 :=
    step C F 1326 1446 1084 120 607 (by decide) f1326 f1446 (by decide) signed120 (by decide)
  have f1830 : I.member F 1830 :=
    step C F 1084 1437 1830 356 1102 (by decide) f1084 f1437 (by decide) signed356 (by decide)
  have f0 : I.member F 0 :=
    step C F 1830 1446 0 1446 0 (by decide) f1830 f1446 (by decide) signed1446 (by decide)
  obtain ⟨G, g47, g48, g0⟩ := cover 47 48 0
  have g774 : I.member G 774 :=
    step C G 48 47 774 4 734 (by decide) g48 g47 (by decide) signed4 (by decide)
  have g748 : I.member G 748 :=
    step C G 0 47 748 47 765 (by decide) g0 g47 (by decide) signed47 (by decide)
  have g1084 : I.member G 1084 :=
    step C G 748 774 1084 29 392 (by decide) g748 g774 (by decide) signed29 (by decide)
  obtain ⟨H, h1299, h1304, h1357⟩ := cover 1299 1304 1357
  have h1326 : I.member H 1326 :=
    step C H 1304 1299 1326 5 32 (by decide) h1304 h1299 (by decide) signed5 (by decide)
  have h1434 : I.member H 1434 :=
    step C H 1357 1299 1434 35 112 (by decide) h1357 h1299 (by decide) signed35 (by decide)
  have h1437 : I.member H 1437 :=
    step C H 1357 1304 1437 28 108 (by decide) h1357 h1304 (by decide) signed28 (by decide)
  have h47 : I.member H 47 :=
    step C H 1437 1434 47 3 1856 (by decide) h1437 h1434 (by decide) signed3 (by decide)
  have separated : F ≠ G := by
    intro planes
    subst G
    have f1434 : I.member F 1434 :=
      step C F 47 1437 1434 1420 1856 (by decide) g47 f1437 (by decide) signed1420 (by decide)
    have f31 : I.member F 31 :=
      step C F 748 1446 31 364 2108 (by decide) g748 f1446 (by decide) signed364 (by decide)
    have f130 : I.member F 130 :=
      step C F 31 48 130 10 92 (by decide) f31 g48 (by decide) signed10 (by decide)
    have f1589 : I.member F 1589 :=
      step C F 130 1830 1589 1216 972 (by decide) f130 f1830 (by decide) signed1216 (by decide)
    have f1063 : I.member F 1063 :=
      step C F 1589 48 1063 892 483 (by decide) f1589 g48 (by decide) signed892 (by decide)
    have triangle : ¬ I.collinear 1437 1434 1326 := by
      intro line
      have v : D 3 = 219 := (E.sums 1437 1434 1326 line).1
      rw [signed3] at v
      exact (by decide : (1856 : Nat) ≠ 219) v
    have coincide : F = H := I.uniquePlane F H 1437 1434 1326
      f1437 f1434 f1326 h1437 h1434 h1326 triangle
    have f1357 : I.member F 1357 := coincide.symm ▸ h1357
    have f1299 : I.member F 1299 := coincide.symm ▸ h1299
    have f1304 : I.member F 1304 := coincide.symm ▸ h1304
    have f1284 : I.member F 1284 :=
      step C F 1357 130 1284 1254 1925 (by decide) f1357 f130 (by decide) signed1254 (by decide)
    have f1066 : I.member F 1066 :=
      step C F 1299 1084 1066 299 281 (by decide) f1299 g1084 (by decide) signed299 (by decide)
    have f2175 : I.member F 2175 :=
      step C F 1284 1446 2175 81 810 (by decide) f1284 f1446 (by decide) signed81 (by decide)
    have f962 : I.member F 962 :=
      step C F 1284 748 962 283 687 (by decide) f1284 g748 (by decide) signed283 (by decide)
    have f1440 : I.member F 1440 :=
      step C F 1284 31 1440 1256 1936 (by decide) f1284 f31 (by decide) signed1256 (by decide)
    have f708 : I.member F 708 :=
      step C F 1066 1063 708 3 1856 (by decide) f1066 f1063 (by decide) signed3 (by decide)
    have f1442 : I.member F 1442 :=
      step C F 2175 748 1442 1457 1095 (by decide) f2175 g748 (by decide) signed1457 (by decide)
    have f1286 : I.member F 1286 :=
      step C F 2175 31 1286 1132 483 (by decide) f2175 f31 (by decide) signed1132 (by decide)
    have f749 : I.member F 749 :=
      step C F 962 1446 749 245 607 (by decide) f962 f1446 (by decide) signed245 (by decide)
    have f842 : I.member F 842 :=
      step C F 962 1326 842 365 607 (by decide) f962 f1326 (by decide) signed365 (by decide)
    have positive : inside (I.member F) joinedLabels :=
      ⟨f1437, f1446, f1326, g1084, f1830, g0, g48, g47, g774, g748, f1434, f31, f130, f1589, f1063, f1357, f1299, f1304, f1284, f1066, f2175, f962, f1440, f708, f1442, f1286, f749, f842, True.intro⟩
    have bound := cap F joinedLabels (by decide) (allInside positive)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line : I.collinear 0 48 1084 :=
    Classical.byContradiction fun hn => separated (I.uniquePlane F G 0 48 1084 f0 f48 f1084 g0 g48 g1084 hn)
  have signed48 : D 48 = 1132 := (E.sums 0 48 1084 line).1
  obtain ⟨Q, q0, q16, q28⟩ := cover 0 16 28
  have q361 : I.member Q 361 :=
    step C Q 16 0 361 16 377 (by decide) q16 q0 (by decide) signed16 (by decide)
  have q83 : I.member Q 83 :=
    step C Q 28 0 83 28 108 (by decide) q28 q0 (by decide) signed28 (by decide)
  have q1091 : I.member Q 1091 :=
    step C Q 28 16 1091 48 1132 (by decide) q28 q16 (by decide) signed48 (by decide)
  have q365 : I.member Q 365 :=
    step C Q 1091 361 365 730 734 (by decide) q1091 q361 (by decide) signed730 (by decide)
  have q245 : I.member Q 245 :=
    step C Q 365 0 245 365 607 (by decide) q365 q0 (by decide) signed365 (by decide)
  have q2 : I.member Q 2 :=
    step C Q 365 28 2 337 392 (by decide) q365 q28 (by decide) signed337 (by decide)
  have q27 : I.member Q 27 :=
    step C Q 365 83 27 282 472 (by decide) q365 q83 (by decide) signed282 (by decide)
  have q1860 : I.member Q 1860 :=
    step C Q 245 28 1860 298 2049 (by decide) q245 q28 (by decide) signed298 (by decide)
  have q730 : I.member Q 730 :=
    step C Q 245 83 730 405 1055 (by decide) q245 q83 (by decide) signed405 (by decide)
  have q1 : I.member Q 1 :=
    step C Q 2 0 1 1 0 (by decide) q2 q0 (by decide) signed1 (by decide)
  have q736 : I.member Q 736 :=
    step C Q 2 16 736 17 742 (by decide) q2 q16 (by decide) signed17 (by decide)
  have q735 : I.member Q 735 :=
    step C Q 2 361 735 362 1095 (by decide) q2 q361 (by decide) signed362 (by decide)
  have q731 : I.member Q 731 :=
    step C Q 2 83 731 81 810 (by decide) q2 q83 (by decide) signed81 (by decide)
  have q10 : I.member Q 10 :=
    step C Q 2 245 10 243 254 (by decide) q2 q245 (by decide) signed243 (by decide)
  have q5 : I.member Q 5 :=
    step C Q 27 0 5 27 32 (by decide) q27 q0 (by decide) signed27 (by decide)
  have q29 : I.member Q 29 :=
    step C Q 27 28 29 1 0 (by decide) q27 q28 (by decide) signed1 (by decide)
  have q9 : I.member Q 9 :=
    step C Q 27 245 9 299 281 (by decide) q27 q245 (by decide) signed299 (by decide)
  have q82 : I.member Q 82 :=
    step C Q 27 2 82 28 108 (by decide) q27 q2 (by decide) signed28 (by decide)
  have q729 : I.member Q 729 :=
    step C Q 1860 365 729 809 650 (by decide) q1860 q365 (by decide) signed809 (by decide)
  have q363 : I.member Q 363 :=
    step C Q 1860 2 363 1418 2108 (by decide) q1860 q2 (by decide) signed1418 (by decide)
  have q4 : I.member Q 4 :=
    step C Q 730 0 4 730 734 (by decide) q730 q0 (by decide) signed730 (by decide)
  have q244 : I.member Q 244 :=
    step C Q 730 28 244 783 999 (by decide) q730 q28 (by decide) signed783 (by decide)
  have q746 : I.member Q 746 :=
    step C Q 730 1091 746 361 377 (by decide) q730 q1091 (by decide) signed361 (by decide)
  have q3 : I.member Q 3 :=
    step C Q 730 365 3 1457 1095 (by decide) q730 q365 (by decide) signed1457 (by decide)
  have q243 : I.member Q 243 :=
    step C Q 730 2 243 731 972 (by decide) q730 q2 (by decide) signed731 (by decide)
  have positive : inside (I.member Q) finalLabels :=
    ⟨q0, q16, q28, q361, q83, q1091, q365, q245, q2, q27, q1860, q730, q1, q736, q735, q731, q10, q5, q29, q9, q82, q729, q363, q4, q244, q746, q3, q243, True.intro⟩
  have bound := cap Q finalLabels (by decide) (allInside positive)
  exact (by decide : ¬ (28 ≤ 27)) bound

end W102.Short1446

#print axioms W102.Short1446.specimen323_nonshort_1446
