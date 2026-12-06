import SignedThirdExclusion

namespace W102.SixthSignedFamily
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

namespace D31T646

private def bannedLabels : List (Fin 2187) :=
  [87, 81, 3, 1940, 1861, 2100, 364, 245, 10, 0, 82, 4, 332, 365, 1, 2, 1858, 729, 1862, 817, 83, 169, 9, 29, 27, 5, 28, 244]

private def joint0Labels : List (Fin 2187) :=
  [0, 142, 623, 640, 708, 722, 7, 34, 56, 136, 1911, 1270, 175, 10, 1507, 1763, 82, 138, 868, 520, 528, 73, 206, 306, 683, 1222, 531, 2028]

private def terminalLabels : List (Fin 2187) :=
  [236, 222, 5, 243, 720, 1862, 83, 1860, 4, 10, 364, 1861, 558, 3, 1501, 82, 1, 1506, 730, 28, 29, 244, 729, 731, 9, 2, 245, 0]

/-- The original signed rows and the 27-point plane bound exclude the given sum. -/
theorem specimen323_excludes_31_646 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (l : List (Fin 2187)), l.Nodup →
      (∀ a ∈ l, I.member P a) → l.length ≤ 27)
    (signed1 : D 1 = 0)
    (signed3 : D 3 = 1856)
    (signed4 : D 4 = 734)
    (signed5 : D 5 = 32)
    (signed10 : D 10 = 92)
    (signed15 : D 15 = 255)
    (signed16 : D 16 = 377)
    (signed17 : D 17 = 742)
    (signed27 : D 27 = 32)
    (signed28 : D 28 = 108)
    (signed35 : D 35 = 112)
    (signed81 : D 81 = 810)
    (signed82 : D 82 = 92)
    (signed87 : D 87 = 1936)
    (signed88 : D 88 = 327)
    (signed89 : D 89 = 112)
    (signed101 : D 101 = 453)
    (signed120 : D 120 = 607)
    (signed121 : D 121 = 1621)
    (signed122 : D 122 = 687)
    (signed136 : D 136 = 108)
    (signed243 : D 243 = 254)
    (signed245 : D 245 = 607)
    (signed250 : D 250 = 2098)
    (signed251 : D 251 = 327)
    (signed262 : D 262 = 254)
    (signed263 : D 263 = 281)
    (signed282 : D 282 = 472)
    (signed283 : D 283 = 687)
    (signed284 : D 284 = 453)
    (signed297 : D 297 = 999)
    (signed354 : D 354 = 377)
    (signed360 : D 360 = 393)
    (signed361 : D 361 = 377)
    (signed362 : D 362 = 1095)
    (signed364 : D 364 = 2108)
    (signed405 : D 405 = 1055)
    (signed406 : D 406 = 327)
    (signed407 : D 407 = 687)
    (signed807 : D 807 = 2108)
    (signed809 : D 809 = 650)
    (signed930 : D 930 = 1621)
    (signed931 : D 931 = 2098)
    (signed1254 : D 1254 = 1925)
    (signed1419 : D 1419 = 2098)
    (signed1420 : D 1420 = 1856)
    (signed1421 : D 1421 = 1936)
    (signed1425 : D 1425 = 1842)
    (signed1426 : D 1426 = 1788)
    : D 31 ≠ 646 := by
  intro signed31
  have assumptionLine : I.collinear 0 31 615 :=
    lineFrom C 0 31 615 31 646 (by decide) (by decide) signed31 (by decide)
  have signed415 : D 415 = 646 := (E.sums 0 31 615 assumptionLine).2.1
  have signed474 : D 474 = 646 := (E.sums 0 31 615 assumptionLine).2.2
  have impossible286 : D 286 ≠ 1462 := by
    intro signed286
    have bannedLine : I.collinear 0 286 2022 :=
      lineFrom C 0 286 2022 286 1462 (by decide) (by decide) signed286 (by decide)
    have signed1288 : D 1288 = 1462 := (E.sums 0 286 2022 bannedLine).2.1
    have signed1011 : D 1011 = 1462 := (E.sums 0 286 2022 bannedLine).2.2
    obtain ⟨Banned, banp87, banp81, banp3⟩ := cover 87 81 3
    have banp1940 : I.member Banned 1940 :=
      step C Banned 81 87 1940 3 1856 (by decide) banp81 banp87 (by decide) signed3 (by decide)
    have banp1861 : I.member Banned 1861 :=
      step C Banned 3 81 1861 87 1936 (by decide) banp3 banp81 (by decide) signed87 (by decide)
    have banp2100 : I.member Banned 2100 :=
      step C Banned 1861 1940 2100 88 327 (by decide) banp1861 banp1940 (by decide) signed88 (by decide)
    have banp364 : I.member Banned 364 :=
      step C Banned 2100 87 364 1011 1462 (by decide) banp2100 banp87 (by decide) signed1011 (by decide)
    have banp245 : I.member Banned 245 :=
      step C Banned 364 81 245 283 687 (by decide) banp364 banp81 (by decide) signed283 (by decide)
    have banp10 : I.member Banned 10 :=
      step C Banned 364 3 10 361 377 (by decide) banp364 banp3 (by decide) signed361 (by decide)
    have banp0 : I.member Banned 0 :=
      step C Banned 364 1861 0 807 2108 (by decide) banp364 banp1861 (by decide) signed807 (by decide)
    have banp82 : I.member Banned 82 :=
      step C Banned 245 3 82 251 327 (by decide) banp245 banp3 (by decide) signed251 (by decide)
    have banp4 : I.member Banned 4 :=
      step C Banned 245 1861 4 931 2098 (by decide) banp245 banp1861 (by decide) signed931 (by decide)
    have banp332 : I.member Banned 332 :=
      step C Banned 245 2100 332 1421 1936 (by decide) banp245 banp2100 (by decide) signed1421 (by decide)
    have banp365 : I.member Banned 365 :=
      step C Banned 10 81 365 101 453 (by decide) banp10 banp81 (by decide) signed101 (by decide)
    have banp1 : I.member Banned 1 :=
      step C Banned 10 1861 1 1425 1842 (by decide) banp10 banp1861 (by decide) signed1425 (by decide)
    have banp2 : I.member Banned 2 :=
      step C Banned 10 245 2 262 254 (by decide) banp10 banp245 (by decide) signed262 (by decide)
    have banp1858 : I.member Banned 1858 :=
      step C Banned 0 87 1858 87 1936 (by decide) banp0 banp87 (by decide) signed87 (by decide)
    have banp729 : I.member Banned 729 :=
      step C Banned 0 81 729 81 810 (by decide) banp0 banp81 (by decide) signed81 (by decide)
    have banp1862 : I.member Banned 1862 :=
      step C Banned 0 3 1862 3 1856 (by decide) banp0 banp3 (by decide) signed3 (by decide)
    have banp817 : I.member Banned 817 :=
      step C Banned 82 87 817 4 734 (by decide) banp82 banp87 (by decide) signed4 (by decide)
    have banp83 : I.member Banned 83 :=
      step C Banned 82 81 83 1 0 (by decide) banp82 banp81 (by decide) signed1 (by decide)
    have banp169 : I.member Banned 169 :=
      step C Banned 82 1940 169 1421 1936 (by decide) banp82 banp1940 (by decide) signed1421 (by decide)
    have banp9 : I.member Banned 9 :=
      step C Banned 82 1861 9 1254 1925 (by decide) banp82 banp1861 (by decide) signed1254 (by decide)
    have banp29 : I.member Banned 29 :=
      step C Banned 82 364 29 282 472 (by decide) banp82 banp364 (by decide) signed282 (by decide)
    have banp27 : I.member Banned 27 :=
      step C Banned 4 81 27 89 112 (by decide) banp4 banp81 (by decide) signed89 (by decide)
    have banp5 : I.member Banned 5 :=
      step C Banned 4 3 5 1 0 (by decide) banp4 banp3 (by decide) signed1 (by decide)
    have banp28 : I.member Banned 28 :=
      step C Banned 4 364 28 360 393 (by decide) banp4 banp364 (by decide) signed360 (by decide)
    have banp244 : I.member Banned 244 :=
      step C Banned 4 10 244 15 255 (by decide) banp4 banp10 (by decide) signed15 (by decide)
    have insideAll : inside (I.member Banned) bannedLabels :=
      ⟨banp87, banp81, banp3, banp1940, banp1861, banp2100, banp364, banp245, banp10, banp0, banp82, banp4, banp332, banp365, banp1, banp2, banp1858, banp729, banp1862, banp817, banp83, banp169, banp9, banp29, banp27, banp5, banp28, banp244, True.intro⟩
    have bound := cap Banned bannedLabels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  obtain ⟨F0, f0p722, f0p708, f0p640⟩ := cover 722 708 640
  have f0p0 : I.member F0 0 :=
    step C F0 708 722 0 16 377 (by decide) f0p708 f0p722 (by decide) signed16 (by decide)
  have f0p623 : I.member F0 623 :=
    step C F0 640 722 623 82 92 (by decide) f0p640 f0p722 (by decide) signed82 (by decide)
  have f0p142 : I.member F0 142 :=
    step C F0 623 708 142 88 327 (by decide) f0p623 f0p708 (by decide) signed88 (by decide)
  obtain ⟨G0, g0p7, g0p0, g0p56⟩ := cover 7 0 56
  have g0p34 : I.member G0 34 :=
    step C G0 0 7 34 5 32 (by decide) g0p0 g0p7 (by decide) signed5 (by decide)
  have g0p142 : I.member G0 142 :=
    step C G0 56 7 142 35 112 (by decide) g0p56 g0p7 (by decide) signed35 (by decide)
  have g0p136 : I.member G0 136 :=
    step C G0 56 0 136 28 108 (by decide) g0p56 g0p0 (by decide) signed28 (by decide)
  have g0p640 : I.member G0 640 :=
    step C G0 34 56 640 31 646 (by decide) g0p34 g0p56 (by decide) signed31 (by decide)
  have g0p1911 : I.member G0 1911 :=
    step C G0 136 142 1911 3 1856 (by decide) g0p136 g0p142 (by decide) signed3 (by decide)
  obtain ⟨H0s2, h0q2p175, h0q2p10, h0q2p708⟩ := cover 175 10 708
  have h0q2p1763 : I.member H0s2 1763 :=
    step C H0s2 10 175 1763 87 1936 (by decide) h0q2p10 h0q2p175 (by decide) signed87 (by decide)
  have h0q2p1507 : I.member H0s2 1507 :=
    step C H0s2 708 10 1507 364 2108 (by decide) h0q2p708 h0q2p10 (by decide) signed364 (by decide)
  have h0q2p1911 : I.member H0s2 1911 :=
    step C H0s2 1507 1763 1911 283 687 (by decide) h0q2p1507 h0q2p1763 (by decide) signed283 (by decide)
  obtain ⟨H0s6, h0q6p175, h0q6p206, h0q6p34⟩ := cover 175 206 34
  have h0q6p520 : I.member H0s6 520 :=
    step C H0s6 206 175 520 31 646 (by decide) h0q6p206 h0q6p175 (by decide) signed31 (by decide)
  have h0q6p306 : I.member H0s6 306 :=
    step C H0s6 34 206 306 101 453 (by decide) h0q6p34 h0q6p206 (by decide) signed101 (by decide)
  have h0q6p528 : I.member H0s6 528 :=
    step C H0s6 520 34 528 243 254 (by decide) h0q6p520 h0q6p34 (by decide) signed243 (by decide)
  have h0q6p73 : I.member H0s6 73 :=
    step C H0s6 528 206 73 407 687 (by decide) h0q6p528 h0q6p206 (by decide) signed407 (by decide)
  have h0q6p10 : I.member H0s6 10 :=
    step C H0s6 73 306 10 263 281 (by decide) h0q6p73 h0q6p306 (by decide) signed263 (by decide)
  have h0q6p1763 : I.member H0s6 1763 :=
    step C H0s6 10 175 1763 87 1936 (by decide) h0q6p10 h0q6p175 (by decide) signed87 (by decide)
  have separate0 : F0 ≠ G0 := by
    intro planes
    subst G0
    have u0p1270 : I.member F0 1270 :=
      step C F0 56 623 1270 405 1055 (by decide) g0p56 f0p623 (by decide) signed405 (by decide)
    have u0p175 : I.member F0 175 :=
      step C F0 136 623 175 245 607 (by decide) g0p136 f0p623 (by decide) signed245 (by decide)
    have nc2 : ¬ I.collinear 175 708 1911 := by
      intro h
      exact impossible286 ((E.sums 175 708 1911 h).1)
    have same0s2 : F0 = H0s2 := I.uniquePlane F0 H0s2 175 708 1911 u0p175 f0p708 g0p1911 h0q2p175 h0q2p708 h0q2p1911 nc2
    have m0q2p10 : I.member F0 10 := same0s2.symm ▸ h0q2p10
    have m0q2p1507 : I.member F0 1507 := same0s2.symm ▸ h0q2p1507
    have m0q2p1763 : I.member F0 1763 := same0s2.symm ▸ h0q2p1763
    have u0p82 : I.member F0 82 :=
      step C F0 10 0 82 10 92 (by decide) m0q2p10 g0p0 (by decide) signed10 (by decide)
    have u0p138 : I.member F0 138 :=
      step C F0 82 136 138 27 32 (by decide) u0p82 g0p136 (by decide) signed27 (by decide)
    have u0p868 : I.member F0 868 :=
      step C F0 138 142 868 4 734 (by decide) u0p138 g0p142 (by decide) signed4 (by decide)
    have same0s6 : F0 = H0s6 := by
      by_cases hx : I.collinear 34 10 175
      · have hy : ¬ I.collinear 34 10 1763 := by
          intro lineY
          have v : D 51 = 207 := (E.sums 34 10 175 hx).1
          have w : D 51 = 1714 := (E.sums 34 10 1763 lineY).1
          exact (by decide : (207 : Nat) ≠ 1714) (v.symm.trans w)
        exact I.uniquePlane F0 H0s6 34 10 1763 g0p34 m0q2p10 m0q2p1763 h0q6p34 h0q6p10 h0q6p1763 hy
      · exact I.uniquePlane F0 H0s6 34 10 175 g0p34 m0q2p10 u0p175 h0q6p34 h0q6p10 h0q6p175 hx
    have m0q6p520 : I.member F0 520 := same0s6.symm ▸ h0q6p520
    have m0q6p528 : I.member F0 528 := same0s6.symm ▸ h0q6p528
    have m0q6p73 : I.member F0 73 := same0s6.symm ▸ h0q6p73
    have m0q6p206 : I.member F0 206 := same0s6.symm ▸ h0q6p206
    have m0q6p306 : I.member F0 306 := same0s6.symm ▸ h0q6p306
    have u0p683 : I.member F0 683 :=
      step C F0 520 708 683 136 108 (by decide) m0q6p520 f0p708 (by decide) signed136 (by decide)
    have u0p1222 : I.member F0 1222 :=
      step C F0 520 7 1222 297 999 (by decide) m0q6p520 g0p7 (by decide) signed297 (by decide)
    have u0p531 : I.member F0 531 :=
      step C F0 520 136 531 354 377 (by decide) m0q6p520 g0p136 (by decide) signed354 (by decide)
    have u0p2028 : I.member F0 2028 :=
      step C F0 528 640 2028 121 1621 (by decide) m0q6p528 g0p640 (by decide) signed121 (by decide)
    have insideAll : inside (I.member F0) joint0Labels :=
      ⟨g0p0, g0p142, f0p623, g0p640, f0p708, f0p722, g0p7, g0p34, g0p56, g0p136, g0p1911, u0p1270, u0p175, m0q2p10, m0q2p1507, m0q2p1763, u0p82, u0p138, u0p868, m0q6p520, m0q6p528, m0q6p73, m0q6p206, m0q6p306, u0p683, u0p1222, u0p531, u0p2028, True.intro⟩
    have bound := cap F0 joint0Labels (by decide) (allInside insideAll)
    exact (by decide : ¬ (28 ≤ 27)) bound
  have line0 : I.collinear 0 142 640 :=
    Classical.byContradiction fun hn => separate0 (I.uniquePlane F0 G0 0 142 640 f0p0 f0p142 f0p640 g0p0 g0p142 g0p640 hn)
  have signed142 : D 142 = 701 := (E.sums 0 142 640 line0).1
  have signed258 : D 258 = 701 := (E.sums 0 142 640 line0).2.1
  have signed443 : D 443 = 701 := (E.sums 0 142 640 line0).2.2
  obtain ⟨Last, lp236, lp222, lp5⟩ := cover 236 222 5
  have lp243 : I.member Last 243 :=
    step C Last 222 236 243 16 377 (by decide) lp222 lp236 (by decide) signed16 (by decide)
  have lp720 : I.member Last 720 :=
    step C Last 5 236 720 120 607 (by decide) lp5 lp236 (by decide) signed120 (by decide)
  have lp1862 : I.member Last 1862 :=
    step C Last 243 5 1862 250 2098 (by decide) lp243 lp5 (by decide) signed250 (by decide)
  have lp83 : I.member Last 83 :=
    step C Last 720 222 83 258 701 (by decide) lp720 lp222 (by decide) signed258 (by decide)
  have lp1860 : I.member Last 1860 :=
    step C Last 83 5 1860 87 1936 (by decide) lp83 lp5 (by decide) signed87 (by decide)
  have lp4 : I.member Last 4 :=
    step C Last 83 243 4 406 327 (by decide) lp83 lp243 (by decide) signed406 (by decide)
  have lp10 : I.member Last 10 :=
    step C Last 83 1862 10 1254 1925 (by decide) lp83 lp1862 (by decide) signed1254 (by decide)
  have lp364 : I.member Last 364 :=
    step C Last 1860 243 364 930 1621 (by decide) lp1860 lp243 (by decide) signed930 (by decide)
  have lp1861 : I.member Last 1861 :=
    step C Last 1860 1862 1861 1 0 (by decide) lp1860 lp1862 (by decide) signed1 (by decide)
  have lp558 : I.member Last 558 :=
    step C Last 4 236 558 122 687 (by decide) lp4 lp236 (by decide) signed122 (by decide)
  have lp3 : I.member Last 3 :=
    step C Last 4 5 3 1 0 (by decide) lp4 lp5 (by decide) signed1 (by decide)
  have lp1501 : I.member Last 1501 :=
    step C Last 4 720 1501 364 2108 (by decide) lp4 lp720 (by decide) signed364 (by decide)
  have lp82 : I.member Last 82 :=
    step C Last 4 1862 82 1421 1936 (by decide) lp4 lp1862 (by decide) signed1421 (by decide)
  have lp1 : I.member Last 1 :=
    step C Last 4 1860 1 1420 1856 (by decide) lp4 lp1860 (by decide) signed1420 (by decide)
  have lp1506 : I.member Last 1506 :=
    step C Last 10 222 1506 121 1621 (by decide) lp10 lp222 (by decide) signed121 (by decide)
  have lp730 : I.member Last 730 :=
    step C Last 10 5 730 17 742 (by decide) lp10 lp5 (by decide) signed17 (by decide)
  have lp28 : I.member Last 28 :=
    step C Last 10 243 28 263 281 (by decide) lp10 lp243 (by decide) signed263 (by decide)
  have lp29 : I.member Last 29 :=
    step C Last 10 1860 29 1426 1788 (by decide) lp10 lp1860 (by decide) signed1426 (by decide)
  have lp244 : I.member Last 244 :=
    step C Last 10 4 244 15 255 (by decide) lp10 lp4 (by decide) signed15 (by decide)
  have lp729 : I.member Last 729 :=
    step C Last 364 5 729 362 1095 (by decide) lp364 lp5 (by decide) signed362 (by decide)
  have lp731 : I.member Last 731 :=
    step C Last 364 1862 731 809 650 (by decide) lp364 lp1862 (by decide) signed809 (by decide)
  have lp9 : I.member Last 9 :=
    step C Last 364 83 9 284 453 (by decide) lp364 lp83 (by decide) signed284 (by decide)
  have lp2 : I.member Last 2 :=
    step C Last 1861 5 2 1420 1856 (by decide) lp1861 lp5 (by decide) signed1420 (by decide)
  have lp245 : I.member Last 245 :=
    step C Last 1861 4 245 1419 2098 (by decide) lp1861 lp4 (by decide) signed1419 (by decide)
  have lp0 : I.member Last 0 :=
    step C Last 1861 364 0 807 2108 (by decide) lp1861 lp364 (by decide) signed807 (by decide)
  have insideAll : inside (I.member Last) terminalLabels :=
    ⟨lp236, lp222, lp5, lp243, lp720, lp1862, lp83, lp1860, lp4, lp10, lp364, lp1861, lp558, lp3, lp1501, lp82, lp1, lp1506, lp730, lp28, lp29, lp244, lp729, lp731, lp9, lp2, lp245, lp0, True.intro⟩
  have bound := cap Last terminalLabels (by decide) (allInside insideAll)
  exact (by decide : ¬ (28 ≤ 27)) bound

end D31T646

end W102.SixthSignedFamily

#print axioms W102.SixthSignedFamily.D31T646.specimen323_excludes_31_646
