import SignedThirdExclusion

namespace W102.NativeSigned256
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

private def assumedShared : List (Fin 2187) := [1722, 1742, 1506, 256, 21, 1524, 13, 0, 261, 1721, 981, 1652, 760, 1113, 8, 735, 733, 1735, 2096, 264, 1803, 499, 5, 955, 1467, 2032, 507, 248]
private def terminalHull : List (Fin 2187) := [1, 3, 16, 28, 250, 763, 33, 87, 737, 1859, 362, 2, 360, 6, 1091, 249, 88, 89, 736, 361, 17, 1858, 15, 7, 0, 729, 365, 35]

/-- The 109 original labels of specimen 323 imply the displayed signed exclusion.
Only the listed 36 original label values enter the proof. -/
theorem specimen323_not_signed_256_1780 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (signed1 : D 1 = 0)
    (signed4 : D 4 = 734)
    (signed5 : D 5 = 32)
    (signed11 : D 11 = 254)
    (signed15 : D 15 = 255)
    (signed16 : D 16 = 377)
    (signed17 : D 17 = 742)
    (signed29 : D 29 = 392)
    (signed35 : D 35 = 112)
    (signed47 : D 47 = 765)
    (signed101 : D 101 = 453)
    (signed121 : D 121 = 1621)
    (signed243 : D 243 = 254)
    (signed262 : D 262 = 254)
    (signed263 : D 263 = 281)
    (signed297 : D 297 = 999)
    (signed298 : D 298 = 2049)
    (signed360 : D 360 = 393)
    (signed361 : D 361 = 377)
    (signed406 : D 406 = 327)
    (signed729 : D 729 = 810)
    (signed735 : D 735 = 734)
    (signed736 : D 736 = 1095)
    (signed749 : D 749 = 1102)
    (signed807 : D 807 = 2108)
    (signed809 : D 809 = 650)
    (signed893 : D 893 = 1055)
    (signed1131 : D 1131 = 650)
    (signed1132 : D 1132 = 483)
    (signed1216 : D 1216 = 972)
    (signed1254 : D 1254 = 1925)
    (signed1255 : D 1255 = 483)
    (signed1417 : D 1417 = 1856)
    (signed1421 : D 1421 = 1936)
    (signed1427 : D 1427 = 1925)
    (signed1455 : D 1455 = 1102)
    : D 256 ≠ 1780 := by
  intro signed256
  obtain ⟨v, col, encoded⟩ := C.through 0 256 (by decide)
  have axis : pairAxis (0 : Fin 2187).val (256 : Fin 2187).val = 256 := by decide
  rw [axis, signed256] at encoded
  have label : thirdLabel 1780 (0 : Fin 2187).val (256 : Fin 2187).val = (1524 : Fin 2187).val := by decide
  have hv : v = 1524 := Fin.ext (encoded.trans label)
  subst v
  have signed1000 : D 1000 = 1780 := (E.sums 0 256 1524 col).2.1
  have signed780 : D 780 = 1780 := (E.sums 0 256 1524 col).2.2
  obtain ⟨F, f1722, f1742, f1506⟩ := cover 1722 1742 1506
  have f256 : I.member F 256 :=
    step C F 1742 1722 256 47 765 (by decide) f1742 f1722 (by decide) signed47 (by decide)
  have f21 : I.member F 21 :=
    step C F 1506 1722 21 297 999 (by decide) f1506 f1722 (by decide) signed297 (by decide)
  have f1524 : I.member F 1524 :=
    step C F 1506 1742 1524 263 281 (by decide) f1506 f1742 (by decide) signed263 (by decide)
  have f13 : I.member F 13 :=
    step C F 21 256 13 262 254 (by decide) f21 f256 (by decide) signed262 (by decide)
  have f0 : I.member F 0 :=
    step C F 1524 256 0 1000 1780 (by decide) f1524 f256 (by decide) signed1000 (by decide)
  have f261 : I.member F 261 :=
    step C F 0 21 261 15 255 (by decide) f0 f21 (by decide) signed15 (by decide)
  have f1721 : I.member F 1721 :=
    step C F 261 1722 1721 735 734 (by decide) f261 f1722 (by decide) signed735 (by decide)
  have f981 : I.member F 981 :=
    step C F 261 256 981 17 742 (by decide) f261 f256 (by decide) signed17 (by decide)
  have f1652 : I.member F 1652 :=
    step C F 981 1506 1652 1254 1925 (by decide) f981 f1506 (by decide) signed1254 (by decide)
  have f760 : I.member F 760 :=
    step C F 1652 261 760 1132 483 (by decide) f1652 f261 (by decide) signed1132 (by decide)
  have f1113 : I.member F 1113 :=
    step C F 760 1506 1113 749 1102 (by decide) f760 f1506 (by decide) signed749 (by decide)
  obtain ⟨G, g8, g0, g13⟩ := cover 8 0 13
  have g735 : I.member G 735 :=
    step C G 0 8 735 4 734 (by decide) g0 g8 (by decide) signed4 (by decide)
  have g733 : I.member G 733 :=
    step C G 13 8 733 17 742 (by decide) g13 g8 (by decide) signed17 (by decide)
  have g760 : I.member G 760 :=
    step C G 733 735 760 5 32 (by decide) g733 g735 (by decide) signed5 (by decide)
  have distinct : F ≠ G := by
    intro equal
    subst G
    have j1735 : I.member F 1735 :=
      step C F 735 1506 1735 780 1780 (by decide) g735 f1506 (by decide) signed780 (by decide)
    have j2096 : I.member F 2096 :=
      step C F 1735 1742 2096 16 377 (by decide) j1735 f1742 (by decide) signed16 (by decide)
    have j264 : I.member F 264 :=
      step C F 2096 261 264 1417 1856 (by decide) j2096 f261 (by decide) signed1417 (by decide)
    have j1803 : I.member F 1803 :=
      step C F 264 1722 1803 729 810 (by decide) j264 f1722 (by decide) signed729 (by decide)
    have j499 : I.member F 499 :=
      step C F 264 256 499 11 254 (by decide) j264 f256 (by decide) signed11 (by decide)
    have j5 : I.member F 5 :=
      step C F 264 21 5 243 254 (by decide) j264 f21 (by decide) signed243 (by decide)
    have j955 : I.member F 955 :=
      step C F 264 1735 955 809 650 (by decide) j264 j1735 (by decide) signed809 (by decide)
    have j1467 : I.member F 1467 :=
      step C F 1803 1524 1467 360 393 (by decide) j1803 f1524 (by decide) signed360 (by decide)
    have j2032 : I.member F 2032 :=
      step C F 1803 1113 2032 780 1780 (by decide) j1803 f1113 (by decide) signed780 (by decide)
    have j507 : I.member F 507 :=
      step C F 499 13 507 243 254 (by decide) j499 g13 (by decide) signed243 (by decide)
    have j248 : I.member F 248 :=
      step C F 5 13 248 11 254 (by decide) j5 g13 (by decide) signed11 (by decide)
    have members : inside (I.member F) assumedShared :=
      ⟨f1722, f1742, f1506, f256, f21, f1524, g13, g0, f261, f1721, f981, f1652, g760, f1113, g8, g735, g733, j1735, j2096, j264, j1803, j499, j5, j955, j1467, j2032, j507, j248, True.intro⟩
    have bound := cap F assumedShared (by decide) (allInside members)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have common : I.collinear 0 13 760 :=
    Classical.byContradiction fun hn => distinct (I.uniquePlane F G 0 13 760 f0 f13 f760 g0 g13 g760 hn)
  have signed13 : D 13 = 773 := (E.sums 0 13 760 common).1
  obtain ⟨Q, q1, q3, q16⟩ := cover 1 3 16
  have q28 : I.member Q 28 :=
    step C Q 3 1 28 5 32 (by decide) q3 q1 (by decide) signed5 (by decide)
  have q250 : I.member Q 250 :=
    step C Q 16 1 250 15 255 (by decide) q16 q1 (by decide) signed15 (by decide)
  have q763 : I.member Q 763 :=
    step C Q 16 3 763 13 773 (by decide) q16 q3 (by decide) signed13 (by decide)
  have q33 : I.member Q 33 :=
    step C Q 763 28 33 735 734 (by decide) q763 q28 (by decide) signed735 (by decide)
  have q87 : I.member Q 87 :=
    step C Q 33 1 87 35 112 (by decide) q33 q1 (by decide) signed35 (by decide)
  have q737 : I.member Q 737 :=
    step C Q 33 16 737 47 765 (by decide) q33 q16 (by decide) signed47 (by decide)
  have q1859 : I.member Q 1859 :=
    step C Q 33 250 1859 298 2049 (by decide) q33 q250 (by decide) signed298 (by decide)
  have q362 : I.member Q 362 :=
    step C Q 87 16 362 101 453 (by decide) q87 q16 (by decide) signed101 (by decide)
  have q2 : I.member Q 2 :=
    step C Q 87 250 2 406 327 (by decide) q87 q250 (by decide) signed406 (by decide)
  have q360 : I.member Q 360 :=
    step C Q 737 1 360 736 1095 (by decide) q737 q1 (by decide) signed736 (by decide)
  have q6 : I.member Q 6 :=
    step C Q 737 250 6 1216 972 (by decide) q737 q250 (by decide) signed1216 (by decide)
  have q1091 : I.member Q 1091 :=
    step C Q 737 763 1091 29 392 (by decide) q737 q763 (by decide) signed29 (by decide)
  have q249 : I.member Q 249 :=
    step C Q 737 87 249 893 1055 (by decide) q737 q87 (by decide) signed893 (by decide)
  have q88 : I.member Q 88 :=
    step C Q 1859 1 88 1421 1936 (by decide) q1859 q1 (by decide) signed1421 (by decide)
  have q89 : I.member Q 89 :=
    step C Q 1859 16 89 1427 1925 (by decide) q1859 q16 (by decide) signed1427 (by decide)
  have q736 : I.member Q 736 :=
    step C Q 1859 87 736 1255 483 (by decide) q1859 q87 (by decide) signed1255 (by decide)
  have q361 : I.member Q 361 :=
    step C Q 1859 737 361 1131 650 (by decide) q1859 q737 (by decide) signed1131 (by decide)
  have q17 : I.member Q 17 :=
    step C Q 362 1 17 361 377 (by decide) q362 q1 (by decide) signed361 (by decide)
  have q1858 : I.member Q 1858 :=
    step C Q 362 250 1858 121 1621 (by decide) q362 q250 (by decide) signed121 (by decide)
  have q15 : I.member Q 15 :=
    step C Q 362 737 15 1455 1102 (by decide) q362 q737 (by decide) signed1455 (by decide)
  have q7 : I.member Q 7 :=
    step C Q 362 1859 7 807 2108 (by decide) q362 q1859 (by decide) signed807 (by decide)
  have q0 : I.member Q 0 :=
    step C Q 2 1 0 1 0 (by decide) q2 q1 (by decide) signed1 (by decide)
  have q729 : I.member Q 729 :=
    step C Q 2 3 729 4 734 (by decide) q2 q3 (by decide) signed4 (by decide)
  have q365 : I.member Q 365 :=
    step C Q 2 28 365 29 392 (by decide) q2 q28 (by decide) signed29 (by decide)
  have q35 : I.member Q 35 :=
    step C Q 2 362 35 360 393 (by decide) q2 q362 (by decide) signed360 (by decide)
  have members : inside (I.member Q) terminalHull :=
    ⟨q1, q3, q16, q28, q250, q763, q33, q87, q737, q1859, q362, q2, q360, q6, q1091, q249, q88, q89, q736, q361, q17, q1858, q15, q7, q0, q729, q365, q35, True.intro⟩
  have bound := cap Q terminalHull (by decide) (allInside members)
  exact (by decide : ¬ (28 ≤ 27)) bound

end W102.NativeSigned256

#print axioms W102.NativeSigned256.specimen323_not_signed_256_1780
