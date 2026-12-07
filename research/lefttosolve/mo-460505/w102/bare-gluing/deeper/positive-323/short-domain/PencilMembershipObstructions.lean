import SignedThirdExclusion

namespace PlaneTranslateCertificate.PencilIncidence

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem signed_line {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D)
    (x y z : Fin 2187) (d t : Nat) (distinct : x ≠ y)
    (axis : pairAxis x.val y.val = d) (value : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.collinear x y z := by
  obtain ⟨w, col, hw⟩ := C.through x y distinct
  rw [axis, value] at hw
  have same : w = z := Fin.ext (hw.trans third)
  exact same ▸ col

private theorem joined {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (hx : I.member P x) (hy : I.member P y)
    (sum : D d = t) (numerals : x ≠ y ∧ pairAxis x.val y.val = d ∧ thirdLabel t x.val y.val = z.val) :
    I.member P z := I.lineClosed P x y z numerals.1 hx hy
      (signed_line I D C x y z d t numerals.1 numerals.2.1 sum numerals.2.2)

private theorem orbit_sides {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (y z : Fin 2187) (d t e f : Nat) (distinct : (0 : Fin 2187) ≠ y)
    (ax : pairAxis 0 y.val = d) (v : D d = t) (third : thirdLabel t 0 y.val = z.val)
    (value : tripleSum 0 y.val z.val = t)
    (ax₁ : pairAxis y.val z.val = e) (ax₂ : pairAxis z.val 0 = f) : D e = t ∧ D f = t := by
  obtain ⟨_, he, hf⟩ := E.sums 0 y z (signed_line I D C 0 y z d t distinct ax v third)
  rw [← ax₁, ← ax₂]
  exact ⟨he.trans value, hf.trans value⟩

private theorem points773_0 :
    (729 : Fin 2187) ≠ 770 ∧ pairAxis 729 770 = 41 ∧ thirdLabel 773 729 770 = 1461 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_1 :
    (0 : Fin 2187) ≠ 1464 ∧ pairAxis 0 1464 = 732 ∧ thirdLabel 773 0 1464 = 1496 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_2 :
    (35 : Fin 2187) ≠ 44 ∧ pairAxis 35 44 = 9 ∧ thirdLabel 1842 35 44 = 1805 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_3 :
    (64 : Fin 2187) ≠ 1805 ∧ pairAxis 64 1805 = 1457 ∧ thirdLabel 1095 64 1805 = 1524 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_4 :
    (44 : Fin 2187) ≠ 48 ∧ pairAxis 44 48 = 16 ∧ thirdLabel 377 44 48 = 402 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_5 :
    (400 : Fin 2187) ≠ 402 ∧ pairAxis 400 402 = 5 ∧ thirdLabel 32 400 402 = 346 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_6 :
    (64 : Fin 2187) ≠ 346 ∧ pairAxis 64 346 = 363 ∧ thirdLabel 392 64 346 = 9 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_7 :
    (296 : Fin 2187) ≠ 1833 ∧ pairAxis 296 1833 = 893 ∧ thirdLabel 1055 296 1833 = 1995 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_8 :
    (296 : Fin 2187) ≠ 1747 ∧ pairAxis 296 1747 = 736 ∧ thirdLabel 1095 296 1747 = 2079 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_9 :
    (296 : Fin 2187) ≠ 1996 ∧ pairAxis 296 1996 = 1216 ∧ thirdLabel 972 296 1996 = 1752 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_10 :
    (537 : Fin 2187) ≠ 1268 ∧ pairAxis 537 1268 = 731 ∧ thirdLabel 972 537 1268 = 52 :=
  ⟨by decide, rfl, rfl⟩

private theorem points773_11 :
    (296 : Fin 2187) ≠ 52 ∧ pairAxis 296 52 = 244 ∧ thirdLabel 972 296 52 = 780 :=
  ⟨by decide, rfl, rfl⟩

/-- Explicit marked incidences, signed sums and exteriority exclude signed total 773. -/
theorem specimen323_excludes_41_773 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane)
    (c2277p537 : I.member (P 2277) 537 ↔ I.member (P 2277) 296)
    (c2277p780 : I.member (P 2277) 780 ↔ I.member (P 2861) 2103)
    (c2277p1752 : I.member (P 2277) 1752 ↔ I.member (P 2277) 1268)
    (c2277p1995 : I.member (P 2277) 1995 ↔ I.member (P 2277) 1747)
    (c2277p2079 : I.member (P 2277) 2079 ↔ I.member (P 2277) 1996)
    (c2485p770 : I.member (P 2485) 770 ↔ I.member (P 2485) 729)
    (c2485p1461 : I.member (P 2485) 1461 ↔ I.member (P 2277) 296)
    (c3067p9 : I.member (P 3067) 9 ↔ I.member (P 2277) 1833)
    (c3067p44 : I.member (P 3067) 44 ↔ I.member (P 2277) 296)
    (c3067p64 : I.member (P 3067) 64 ↔ I.member (P 3067) 35)
    (c3067p400 : I.member (P 3067) 400 ↔ I.member (P 3067) 35)
    (c3067p1524 : I.member (P 3067) 1524 ↔ I.member (P 3067) 48)
    (c3173p1464 : I.member (P 3173) 1464 ↔ I.member (P 3173) 0)
    (c3173p1496 : I.member (P 3173) 1496 ↔ I.member (P 3067) 35)
    (s5 : D 5 = 32)
    (s9 : D 9 = 1842)
    (s16 : D 16 = 377)
    (s244 : D 244 = 972)
    (s363 : D 363 = 392)
    (s731 : D 731 = 972)
    (s736 : D 736 = 1095)
    (s893 : D 893 = 1055)
    (s1216 : D 1216 = 972)
    (s1457 : D 1457 = 1095)
    (m5434695 : I.member (P 2485) 729)
    (m6939351 : I.member (P 3173) 0)
    (exterior : ¬ I.member (P 2861) 2103) : D 41 ≠ 773 := by
  intro assumed
  have sides := orbit_sides I D C E 41 732 41 773 802 732
    (by decide) (by decide) assumed (by decide) (by decide) (by decide) (by decide)
  have s732 : D 732 = 773 := sides.2
  have m212219 : I.member (P 2277) 296 :=
    c2485p1461.mp (joined I D C (P 2485) 729 770 1461 41 773 m5434695 (c2485p770.mpr m5434695) assumed points773_0)
  have m48154 : I.member (P 3067) 35 :=
    c3173p1496.mp (joined I D C (P 3173) 0 1464 1496 732 773 m6939351 (c3173p1464.mpr m6939351) s732 points773_1)
  have m6709334 : I.member (P 3067) 1805 :=
    joined I D C (P 3067) 35 44 1805 9 1842 m48154 (c3067p44.mpr m212219) s9 points773_2
  have m1460187 : I.member (P 3067) 48 :=
    c3067p1524.mp (joined I D C (P 3067) 64 1805 1524 1457 1095 (c3067p64.mpr m48154) m6709334 s1457 points773_3)
  have m1292597 : I.member (P 3067) 402 :=
    joined I D C (P 3067) 44 48 402 16 377 (c3067p44.mpr m212219) m1460187 s16 points773_4
  have m6707875 : I.member (P 3067) 346 :=
    joined I D C (P 3067) 400 402 346 5 32 (c3067p400.mpr m48154) m1292597 s5 points773_5
  have m6 : I.member (P 2277) 1833 :=
    c3067p9.mp (joined I D C (P 3067) 64 346 9 363 392 (c3067p64.mpr m48154) m6707875 s363 points773_6)
  have m1352469 : I.member (P 2277) 1747 :=
    c2277p1995.mp (joined I D C (P 2277) 296 1833 1995 893 1055 m212219 m6 s893 points773_7)
  have m1076884 : I.member (P 2277) 1996 :=
    c2277p2079.mp (joined I D C (P 2277) 296 1747 2079 736 1095 m212219 m1352469 s736 points773_8)
  have m871164 : I.member (P 2277) 1268 :=
    c2277p1752.mp (joined I D C (P 2277) 296 1996 1752 1216 972 m212219 m1076884 s1216 points773_9)
  have m101505 : I.member (P 2277) 52 :=
    joined I D C (P 2277) 537 1268 52 731 972 (c2277p537.mpr m212219) m871164 s731 points773_10
  have m786308 : I.member (P 2861) 2103 :=
    c2277p780.mp (joined I D C (P 2277) 296 52 780 244 972 m212219 m101505 s244 points773_11)
  exact exterior m786308

private theorem points1023_0 :
    (5 : Fin 2187) ≠ 72 ∧ pairAxis 5 72 = 41 ∧ thirdLabel 1023 5 72 = 1030 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1023_1 :
    (82 : Fin 2187) ≠ 120 ∧ pairAxis 82 120 = 41 ∧ thirdLabel 1023 82 120 = 1067 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1023_2 :
    (26 : Fin 2187) ≠ 79 ∧ pairAxis 26 79 = 28 ∧ thirdLabel 108 26 79 = 159 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1023_3 :
    (0 : Fin 2187) ≠ 79 ∧ pairAxis 0 79 = 41 ∧ thirdLabel 1023 0 79 = 1028 :=
  ⟨by decide, rfl, rfl⟩

/-- Explicit marked incidences, signed sums and exteriority exclude signed total 1023. -/
theorem specimen323_excludes_41_1023 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (_E : SignedEncoding I D)
    (P : Nat → Plane)
    (c169p1028 : I.member (P 169) 1028 ↔ I.member (P 1796) 209)
    (c268p159 : I.member (P 268) 159 ↔ I.member (P 169) 79)
    (c797p72 : I.member (P 797) 72 ↔ I.member (P 797) 5)
    (c797p1030 : I.member (P 797) 1030 ↔ I.member (P 268) 26)
    (c973p82 : I.member (P 973) 82 ↔ I.member (P 973) 487)
    (c973p120 : I.member (P 973) 120 ↔ I.member (P 973) 487)
    (c973p1067 : I.member (P 973) 1067 ↔ I.member (P 268) 79)
    (s28 : D 28 = 108)
    (m369603 : I.member (P 169) 0)
    (m1743039 : I.member (P 797) 5)
    (m2127951 : I.member (P 973) 487)
    (exterior : ¬ I.member (P 1796) 209) : D 41 ≠ 1023 := by
  intro assumed
  have m72175 : I.member (P 268) 26 :=
    c797p1030.mp (joined I D C (P 797) 5 72 1030 41 1023 m1743039 (c797p72.mpr m1743039) assumed points1023_0)
  have m89769 : I.member (P 268) 79 :=
    c973p1067.mp (joined I D C (P 973) 82 120 1067 41 1023 (c973p82.mpr m2127951) (c973p120.mpr m2127951) assumed points1023_1)
  have m85318 : I.member (P 169) 79 :=
    c268p159.mp (joined I D C (P 268) 26 79 159 28 108 m72175 m89769 s28 points1023_2)
  have m370143 : I.member (P 1796) 209 :=
    c169p1028.mp (joined I D C (P 169) 0 79 1028 41 1023 m369603 m85318 assumed points1023_3)
  exact exterior m370143

private theorem points1854_0 :
    (0 : Fin 2187) ≠ 41 ∧ pairAxis 0 41 = 41 ∧ thirdLabel 1854 0 41 = 1825 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1854_1 :
    (0 : Fin 2187) ≠ 41 ∧ pairAxis 0 41 = 41 ∧ thirdLabel 1854 0 41 = 1825 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1854_2 :
    (190 : Fin 2187) ≠ 1484 ∧ pairAxis 190 1484 = 932 ∧ thirdLabel 2049 190 1484 = 702 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1854_3 :
    (222 : Fin 2187) ≠ 702 ∧ pairAxis 222 702 = 249 ∧ thirdLabel 255 222 702 = 717 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1854_4 :
    (1835 : Fin 2187) ≠ 1423 ∧ pairAxis 1835 1423 = 1384 ∧ thirdLabel 1854 1835 1423 = 1794 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1854_5 :
    (749 : Fin 2187) ≠ 357 ∧ pairAxis 749 357 = 1454 ∧ thirdLabel 1854 749 357 = 760 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1854_6 :
    (40 : Fin 2187) ≠ 731 ∧ pairAxis 40 731 = 808 ∧ thirdLabel 1621 40 731 = 970 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1854_7 :
    (222 : Fin 2187) ≠ 970 ∧ pairAxis 222 970 = 748 ∧ thirdLabel 765 222 970 = 188 :=
  ⟨by decide, rfl, rfl⟩

/-- Explicit marked incidences, signed sums and exteriority exclude signed total 1854. -/
theorem specimen323_excludes_41_1854 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (P : Nat → Plane)
    (c33p41 : I.member (P 33) 41 ↔ I.member (P 33) 0)
    (c404p40 : I.member (P 404) 40 ↔ I.member (P 33) 1825)
    (c404p188 : I.member (P 404) 188 ↔ I.member (P 2003) 1442)
    (c404p190 : I.member (P 404) 190 ↔ I.member (P 33) 1825)
    (c404p222 : I.member (P 404) 222 ↔ I.member (P 33) 1825)
    (c404p357 : I.member (P 404) 357 ↔ I.member (P 46) 1794)
    (c404p717 : I.member (P 404) 717 ↔ I.member (P 46) 1423)
    (c404p760 : I.member (P 404) 760 ↔ I.member (P 404) 731)
    (c3171p0 : I.member (P 3171) 0 ↔ I.member (P 3171) 2186)
    (c3171p41 : I.member (P 3171) 41 ↔ I.member (P 3171) 2186)
    (c3171p1825 : I.member (P 3171) 1825 ↔ I.member (P 404) 1484)
    (s249 : D 249 = 255)
    (s748 : D 748 = 765)
    (s808 : D 808 = 1621)
    (s932 : D 932 = 2049)
    (m72171 : I.member (P 33) 0)
    (m100602 : I.member (P 46) 1835)
    (m883548 : I.member (P 404) 749)
    (m6934977 : I.member (P 3171) 2186)
    (exterior : ¬ I.member (P 2003) 1442) : D 41 ≠ 1854 := by
  intro assumed
  have sides := orbit_sides I D C E 41 1825 41 1854 1384 1454
    (by decide) (by decide) assumed (by decide) (by decide) (by decide) (by decide)
  have s1384 : D 1384 = 1854 := sides.1
  have s1454 : D 1454 = 1854 := sides.2
  have m47377 : I.member (P 33) 1825 :=
    joined I D C (P 33) 0 41 1825 41 1854 m72171 (c33p41.mpr m72171) assumed points1854_0
  have m884302 : I.member (P 404) 1484 :=
    c3171p1825.mp (joined I D C (P 3171) 0 41 1825 41 1854 (c3171p0.mpr m6934977) (c3171p41.mpr m6934977) assumed points1854_1)
  have m884250 : I.member (P 404) 702 :=
    joined I D C (P 404) 190 1484 702 932 2049 (c404p190.mpr m47377) m884302 s932 points1854_2
  have m6 : I.member (P 46) 1423 :=
    c404p717.mp (joined I D C (P 404) 222 702 717 249 255 (c404p222.mpr m47377) m884250 s249 points1854_3)
  have m6575 : I.member (P 46) 1794 :=
    joined I D C (P 46) 1835 1423 1794 1384 1854 m100602 m6 s1384 points1854_4
  have m883792 : I.member (P 404) 731 :=
    c404p760.mp (joined I D C (P 404) 749 357 760 1454 1854 m883548 (c404p357.mpr m6575) s1454 points1854_5)
  have m884518 : I.member (P 404) 970 :=
    joined I D C (P 404) 40 731 970 808 1621 (c404p40.mpr m47377) m883792 s808 points1854_6
  have m730907 : I.member (P 2003) 1442 :=
    c404p188.mp (joined I D C (P 404) 222 970 188 748 765 (c404p222.mpr m47377) m884518 s748 points1854_7)
  exact exterior m730907

private theorem points1934_0 :
    (250 : Fin 2187) ≠ 320 ∧ pairAxis 250 320 = 41 ∧ thirdLabel 1934 250 320 = 2132 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_1 :
    (487 : Fin 2187) ≠ 566 ∧ pairAxis 487 566 = 41 ∧ thirdLabel 1934 487 566 = 1640 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_2 :
    (1712 : Fin 2187) ≠ 1356 ∧ pairAxis 1712 1356 = 1418 ∧ thirdLabel 2108 1712 1356 = 2073 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_3 :
    (820 : Fin 2187) ≠ 2073 ∧ pairAxis 820 2073 = 1256 ∧ thirdLabel 1936 820 2073 = 1995 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_4 :
    (1903 : Fin 2187) ≠ 1995 ∧ pairAxis 1903 1995 = 338 ∧ thirdLabel 472 1903 1995 = 1713 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_5 :
    (1712 : Fin 2187) ≠ 1713 ∧ pairAxis 1712 1713 = 4 ∧ thirdLabel 734 1712 1713 = 252 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_6 :
    (1550 : Fin 2187) ≠ 1062 ∧ pairAxis 1550 1062 = 1217 ∧ thirdLabel 1055 1550 1062 = 900 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_7 :
    (820 : Fin 2187) ≠ 900 ∧ pairAxis 820 900 = 83 ∧ thirdLabel 108 820 900 = 848 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_8 :
    (1550 : Fin 2187) ≠ 848 ∧ pairAxis 1550 848 = 783 ∧ thirdLabel 999 1550 848 = 1064 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_9 :
    (820 : Fin 2187) ≠ 1064 ∧ pairAxis 820 1064 = 244 ∧ thirdLabel 972 820 1064 = 1548 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_10 :
    (539 : Fin 2187) ≠ 1548 ∧ pairAxis 539 1548 = 1421 ∧ thirdLabel 1936 539 1548 = 617 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_11 :
    (48 : Fin 2187) ≠ 617 ∧ pairAxis 48 617 = 406 ∧ thirdLabel 327 48 617 = 538 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_12 :
    (539 : Fin 2187) ≠ 538 ∧ pairAxis 539 538 = 1 ∧ thirdLabel 0 539 538 = 537 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_13 :
    (48 : Fin 2187) ≠ 537 ∧ pairAxis 48 537 = 249 ∧ thirdLabel 255 48 537 = 516 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_14 :
    (539 : Fin 2187) ≠ 516 ∧ pairAxis 539 516 = 16 ∧ thirdLabel 377 539 516 = 141 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_15 :
    (48 : Fin 2187) ≠ 141 ∧ pairAxis 48 141 = 120 ∧ thirdLabel 607 48 141 = 535 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_16 :
    (539 : Fin 2187) ≠ 535 ∧ pairAxis 539 535 = 4 ∧ thirdLabel 734 539 535 = 1265 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_17 :
    (48 : Fin 2187) ≠ 1264 ∧ pairAxis 48 1264 = 1216 ∧ thirdLabel 972 48 1264 = 536 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_18 :
    (539 : Fin 2187) ≠ 536 ∧ pairAxis 539 536 = 3 ∧ thirdLabel 1856 539 536 = 1549 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_19 :
    (820 : Fin 2187) ≠ 1549 ∧ pairAxis 820 1549 = 729 ∧ thirdLabel 810 820 1549 = 901 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_20 :
    (48 : Fin 2187) ≠ 172 ∧ pairAxis 48 172 = 122 ∧ thirdLabel 687 48 172 = 497 :=
  ⟨by decide, rfl, rfl⟩

private theorem points1934_21 :
    (1903 : Fin 2187) ≠ 1270 ∧ pairAxis 1903 1270 = 1443 ∧ thirdLabel 349 1903 1270 = 419 :=
  ⟨by decide, rfl, rfl⟩

/-- Explicit marked incidences, signed sums and exteriority exclude signed total 1934. -/
theorem specimen323_excludes_41_1934 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (_E : SignedEncoding I D)
    (P : Nat → Plane)
    (c106p320 : I.member (P 106) 320 ↔ I.member (P 106) 250)
    (c321p487 : I.member (P 321) 487 ↔ I.member (P 321) 1620)
    (c321p566 : I.member (P 321) 566 ↔ I.member (P 321) 1620)
    (c2296p48 : I.member (P 2296) 48 ↔ I.member (P 106) 2132)
    (c2296p419 : I.member (P 2296) 419 ↔ I.member (P 3436) 1841)
    (c2296p539 : I.member (P 2296) 539 ↔ I.member (P 106) 2132)
    (c2296p820 : I.member (P 2296) 820 ↔ I.member (P 321) 1640)
    (c2296p901 : I.member (P 2296) 901 ↔ I.member (P 2296) 172)
    (c2296p1062 : I.member (P 2296) 1062 ↔ I.member (P 2296) 252)
    (c2296p1265 : I.member (P 2296) 1265 ↔ I.member (P 2296) 1264)
    (c2296p1270 : I.member (P 2296) 1270 ↔ I.member (P 2296) 497)
    (c2296p1356 : I.member (P 2296) 1356 ↔ I.member (P 321) 1640)
    (c2296p1550 : I.member (P 2296) 1550 ↔ I.member (P 106) 2132)
    (c2296p1712 : I.member (P 2296) 1712 ↔ I.member (P 106) 2132)
    (c2296p1903 : I.member (P 2296) 1903 ↔ I.member (P 106) 2132)
    (s1 : D 1 = 0)
    (s3 : D 3 = 1856)
    (s4 : D 4 = 734)
    (s16 : D 16 = 377)
    (s83 : D 83 = 108)
    (s120 : D 120 = 607)
    (s122 : D 122 = 687)
    (s244 : D 244 = 972)
    (s249 : D 249 = 255)
    (s338 : D 338 = 472)
    (s406 : D 406 = 327)
    (s729 : D 729 = 810)
    (s783 : D 783 = 999)
    (s1216 : D 1216 = 972)
    (s1217 : D 1217 = 1055)
    (s1256 : D 1256 = 1936)
    (s1418 : D 1418 = 2108)
    (s1421 : D 1421 = 1936)
    (s1443 : D 1443 = 349)
    (m231822 : I.member (P 106) 250)
    (m702027 : I.member (P 321) 1620)
    (exterior : ¬ I.member (P 3436) 1841) : D 41 ≠ 1934 := by
  intro assumed
  have m232132 : I.member (P 106) 2132 :=
    joined I D C (P 106) 250 320 2132 41 1934 m231822 (c106p320.mpr m231822) assumed points1934_0
  have m703503 : I.member (P 321) 1640 :=
    joined I D C (P 321) 487 566 1640 41 1934 (c321p487.mpr m702027) (c321p566.mpr m702027) assumed points1934_1
  have m5023425 : I.member (P 2296) 2073 :=
    joined I D C (P 2296) 1712 1356 2073 1418 2108 (c2296p1712.mpr m232132) (c2296p1356.mpr m703503) s1418 points1934_2
  have m5023347 : I.member (P 2296) 1995 :=
    joined I D C (P 2296) 820 2073 1995 1256 1936 (c2296p820.mpr m703503) m5023425 s1256 points1934_3
  have m5023065 : I.member (P 2296) 1713 :=
    joined I D C (P 2296) 1903 1995 1713 338 472 (c2296p1903.mpr m232132) m5023347 s338 points1934_4
  have m75968 : I.member (P 2296) 252 :=
    joined I D C (P 2296) 1712 1713 252 4 734 (c2296p1712.mpr m232132) m5023065 s4 points1934_5
  have m668554 : I.member (P 2296) 900 :=
    joined I D C (P 2296) 1550 1062 900 1217 1055 (c2296p1550.mpr m232132) (c2296p1062.mpr m75968) s1217 points1934_6
  have m5022200 : I.member (P 2296) 848 :=
    joined I D C (P 2296) 820 900 848 83 108 (c2296p820.mpr m703503) m668554 s83 points1934_7
  have m166524 : I.member (P 2296) 1064 :=
    joined I D C (P 2296) 1550 848 1064 783 999 (c2296p1550.mpr m232132) m5022200 s783 points1934_8
  have m1329088 : I.member (P 2296) 1548 :=
    joined I D C (P 2296) 820 1064 1548 244 972 (c2296p820.mpr m703503) m166524 s244 points1934_9
  have m5021969 : I.member (P 2296) 617 :=
    joined I D C (P 2296) 539 1548 617 1421 1936 (c2296p539.mpr m232132) m1329088 s1421 points1934_10
  have m5021890 : I.member (P 2296) 538 :=
    joined I D C (P 2296) 48 617 538 406 327 (c2296p48.mpr m232132) m5021969 s406 points1934_11
  have m5021889 : I.member (P 2296) 537 :=
    joined I D C (P 2296) 539 538 537 1 0 (c2296p539.mpr m232132) m5021890 s1 points1934_12
  have m5021868 : I.member (P 2296) 516 :=
    joined I D C (P 2296) 48 537 516 249 255 (c2296p48.mpr m232132) m5021889 s249 points1934_13
  have m223877 : I.member (P 2296) 141 :=
    joined I D C (P 2296) 539 516 141 16 377 (c2296p539.mpr m232132) m5021868 s16 points1934_14
  have m5021887 : I.member (P 2296) 535 :=
    joined I D C (P 2296) 48 141 535 120 607 (c2296p48.mpr m232132) m223877 s120 points1934_15
  have m6 : I.member (P 2296) 1264 :=
    c2296p1265.mp (joined I D C (P 2296) 539 535 1265 4 734 (c2296p539.mpr m232132) m5021887 s4 points1934_16)
  have m5021888 : I.member (P 2296) 536 :=
    joined I D C (P 2296) 48 1264 536 1216 972 (c2296p48.mpr m232132) m6 s1216 points1934_17
  have m106562 : I.member (P 2296) 1549 :=
    joined I D C (P 2296) 539 536 1549 3 1856 (c2296p539.mpr m232132) m5021888 s3 points1934_18
  have m486305 : I.member (P 2296) 172 :=
    c2296p901.mp (joined I D C (P 2296) 820 1549 901 729 810 (c2296p820.mpr m703503) m106562 s729 points1934_19)
  have m503801 : I.member (P 2296) 497 :=
    joined I D C (P 2296) 48 172 497 122 687 (c2296p48.mpr m232132) m486305 s122 points1934_20
  have m8955 : I.member (P 3436) 1841 :=
    c2296p419.mp (joined I D C (P 2296) 1903 1270 419 1443 349 (c2296p1903.mpr m232132) (c2296p1270.mpr m503801) s1443 points1934_21)
  exact exterior m8955

end PlaneTranslateCertificate.PencilIncidence

#print axioms PlaneTranslateCertificate.PencilIncidence.specimen323_excludes_41_773
#print axioms PlaneTranslateCertificate.PencilIncidence.specimen323_excludes_41_1023
#print axioms PlaneTranslateCertificate.PencilIncidence.specimen323_excludes_41_1854
#print axioms PlaneTranslateCertificate.PencilIncidence.specimen323_excludes_41_1934
