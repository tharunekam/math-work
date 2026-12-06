import SignedJoinTrace

namespace PlaneTranslateCertificate.SignedJoinTrace

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem other_sides {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (x y z : Fin 2187) (d t : Nat) (hxy : x ≠ y)
    (axis : pairAxis x.val y.val = d) (value : D d = t)
    (third : thirdLabel t x.val y.val = z.val)
    (sum : tripleSum x.val y.val z.val = t) :
    D (pairAxis y.val z.val) = t ∧ D (pairAxis z.val x.val) = t := by
  obtain ⟨v, col, h⟩ := C.through x y hxy
  rw [axis, value] at h
  have hz : v = z := Fin.ext (h.trans third)
  have line : I.collinear x y z := hz ▸ col
  have sides := E.sums x y z line
  exact ⟨sides.2.1.trans sum, sides.2.2.trans sum⟩

private def b92_780_1297_33Signs : List (Nat × Nat) :=
  [(3, 1856), (250, 2098), (244, 972), (934, 780), (243, 254), (1330, 33), (81, 810), (749, 1102), (1216, 972), (747, 742), (730, 734), (1132, 483), (137, 472), (748, 765), (100, 1925), (10, 92), (263, 281), (1444, 2049), (1418, 2108), (1131, 650), (122, 687), (82, 92), (1297, 33), (845, 780), (783, 999)]

private def b92_780_1297_33Steps : List Step :=
  [⟨3, 0, 3, 1856, 1862⟩,
   ⟨491, 0, 250, 2098, 1619⟩,
   ⟨491, 3, 244, 972, 1219⟩,
   ⟨1619, 3, 934, 780, 1681⟩,
   ⟨1619, 1862, 243, 254, 1600⟩,
   ⟨1681, 491, 1330, 33, 1113⟩,
   ⟨1600, 1681, 81, 810, 142⟩,
   ⟨1113, 1862, 749, 1102, 1379⟩,
   ⟨1113, 1600, 1216, 972, 872⟩,
   ⟨872, 1619, 747, 742, 882⟩,
   ⟨872, 142, 730, 734, 137⟩,
   ⟨882, 491, 1132, 483, 2029⟩,
   ⟨137, 0, 137, 472, 338⟩,
   ⟨137, 882, 748, 765, 100⟩,
   ⟨100, 0, 100, 1925, 1852⟩,
   ⟨1852, 1862, 10, 92, 1934⟩,
   ⟨1852, 1619, 263, 281, 1556⟩,
   ⟨1934, 1219, 1444, 2049, 2148⟩,
   ⟨1934, 100, 1418, 2108, 437⟩,
   ⟨2148, 3, 1131, 650, 803⟩,
   ⟨2148, 2029, 122, 687, 1868⟩,
   ⟨803, 882, 82, 92, 783⟩,
   ⟨1868, 3, 1297, 33, 1324⟩,
   ⟨1868, 1113, 845, 780, 1051⟩,
   ⟨783, 0, 783, 999, 297⟩]

private def b92_780_1297_33Points : List (Fin 2187) :=
  [297, 1051, 1324, 783, 1868, 803, 437, 2148, 1556, 1934, 1852, 100, 338, 2029, 137, 882, 872, 1379, 142, 1113, 1600, 1681, 1219, 1619, 1862, 0, 3, 491]

/-- This pair of signed orbits forces a 28-point plane from (0,3,491). -/
theorem specimen323_excludes_92_780_1297_33 {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (a3 : D 3 = 1856)
    (a10 : D 10 = 92)
    (a81 : D 81 = 810)
    (a82 : D 82 = 92)
    (a100 : D 100 = 1925)
    (a122 : D 122 = 687)
    (a137 : D 137 = 472)
    (a243 : D 243 = 254)
    (a244 : D 244 = 972)
    (a250 : D 250 = 2098)
    (a263 : D 263 = 281)
    (a730 : D 730 = 734)
    (a747 : D 747 = 742)
    (a748 : D 748 = 765)
    (a749 : D 749 = 1102)
    (a783 : D 783 = 999)
    (a1131 : D 1131 = 650)
    (a1132 : D 1132 = 483)
    (a1216 : D 1216 = 972)
    (a1418 : D 1418 = 2108)
    (a1444 : D 1444 = 2049)
    (a92 : D 92 = 780) : D 1297 ≠ 33 := by
  intro a1297
  have sides92 := other_sides I D C E 0 92 934 92 780
    (by decide) (by decide) a92 (by decide) (by decide)
  have a845 : D 845 = 780 := sides92.1
  have a934 : D 934 = 780 := sides92.2
  have sides1297 := other_sides I D C E 0 1297 1898 1297 33
    (by decide) (by decide) a1297 (by decide) (by decide)
  have a1330 : D 1330 = 33 := sides1297.1
  obtain ⟨P, p0, p1, p2⟩ := cover 0 3 491
  have sig : Facts (fun a : Nat × Nat => D a.1 = a.2) b92_780_1297_33Signs :=
    ⟨a3, a250, a244, a934, a243, a1330, a81, a749, a1216, a747, a730, a1132, a137, a748, a100, a10, a263, a1444, a1418, a1131, a122, a82, a1297, a845, a783, True.intro⟩
  have mem : Facts (I.member P) ([0,3,491] : List (Fin 2187)) :=
    ⟨p0,p1,p2,True.intro⟩
  exact capacity_contradiction I D C P 27 (cap P) b92_780_1297_33Signs b92_780_1297_33Steps [0,3,491] b92_780_1297_33Points sig mem (by decide) (by decide) (by decide)

private def b92_624_112_1129Signs : List (Nat × Nat) :=
  [(11, 254), (100, 1925), (92, 624), (1160, 1129), (807, 2108), (121, 1621), (356, 1102), (244, 972), (298, 2049), (9, 1842), (731, 972), (1215, 999), (245, 607), (1417, 1856), (1426, 1788), (1, 0), (1418, 2108), (29, 392), (299, 281), (1455, 1102), (336, 393), (34, 32), (15, 255)]

private def b92_624_112_1129Steps : List Step :=
  [⟨11, 0, 11, 254, 243⟩,
   ⟨100, 0, 100, 1925, 1852⟩,
   ⟨100, 11, 92, 624, 543⟩,
   ⟨543, 1852, 1160, 1129, 1740⟩,
   ⟨1740, 243, 807, 2108, 242⟩,
   ⟨242, 0, 121, 1621, 1499⟩,
   ⟨1499, 1852, 356, 1102, 31⟩,
   ⟨1499, 1740, 244, 972, 40⟩,
   ⟨31, 543, 298, 2049, 1559⟩,
   ⟨40, 31, 9, 1842, 1801⟩,
   ⟨1559, 100, 731, 972, 1800⟩,
   ⟨1801, 100, 1215, 999, 1585⟩,
   ⟨1801, 1559, 245, 607, 1894⟩,
   ⟨1800, 31, 1417, 1856, 34⟩,
   ⟨1800, 40, 1426, 1788, 59⟩,
   ⟨1800, 1801, 1, 0, 1802⟩,
   ⟨1585, 543, 1418, 2108, 97⟩,
   ⟨1585, 1559, 29, 392, 1895⟩,
   ⟨1585, 1800, 299, 281, 1540⟩,
   ⟨1894, 100, 1455, 1102, 1541⟩,
   ⟨1894, 1740, 92, 624, 1646⟩,
   ⟨1894, 1800, 121, 1621, 1203⟩,
   ⟨1894, 1585, 336, 393, 1561⟩,
   ⟨34, 0, 34, 32, 7⟩,
   ⟨34, 40, 15, 255, 274⟩]

private def b92_624_112_1129Points : List (Fin 2187) :=
  [274, 7, 1561, 1203, 1646, 1541, 1540, 1895, 97, 1802, 59, 34, 1894, 1585, 1800, 1801, 1559, 40, 31, 1499, 242, 1740, 543, 1852, 243, 0, 11, 100]

/-- This pair of signed orbits forces a 28-point plane from (0,11,100). -/
theorem specimen323_excludes_92_624_112_1129 {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D)
    (cover : ∀ a b c : Fin 2187, ∃ P, I.member P a ∧ I.member P b ∧ I.member P c)
    (cap : ∀ (P : Plane) (ls : List (Fin 2187)), ls.Nodup →
      (∀ x ∈ ls, I.member P x) → ls.length ≤ 27)
    (a1 : D 1 = 0)
    (a9 : D 9 = 1842)
    (a11 : D 11 = 254)
    (a15 : D 15 = 255)
    (a29 : D 29 = 392)
    (a34 : D 34 = 32)
    (a100 : D 100 = 1925)
    (a121 : D 121 = 1621)
    (a244 : D 244 = 972)
    (a245 : D 245 = 607)
    (a298 : D 298 = 2049)
    (a299 : D 299 = 281)
    (a336 : D 336 = 393)
    (a356 : D 356 = 1102)
    (a731 : D 731 = 972)
    (a807 : D 807 = 2108)
    (a1215 : D 1215 = 999)
    (a1417 : D 1417 = 1856)
    (a1418 : D 1418 = 2108)
    (a1426 : D 1426 = 1788)
    (a1455 : D 1455 = 1102)
    (a92 : D 92 = 624) : D 112 ≠ 1129 := by
  intro a112
  have sides112 := other_sides I D C E 0 112 1017 112 1129
    (by decide) (by decide) a112 (by decide) (by decide)
  have a1160 : D 1160 = 1129 := sides112.1
  obtain ⟨P, p0, p1, p2⟩ := cover 0 11 100
  have sig : Facts (fun a : Nat × Nat => D a.1 = a.2) b92_624_112_1129Signs :=
    ⟨a11, a100, a92, a1160, a807, a121, a356, a244, a298, a9, a731, a1215, a245, a1417, a1426, a1, a1418, a29, a299, a1455, a336, a34, a15, True.intro⟩
  have mem : Facts (I.member P) ([0,11,100] : List (Fin 2187)) :=
    ⟨p0,p1,p2,True.intro⟩
  exact capacity_contradiction I D C P 27 (cap P) b92_624_112_1129Signs b92_624_112_1129Steps [0,11,100] b92_624_112_1129Points sig mem (by decide) (by decide) (by decide)

end PlaneTranslateCertificate.SignedJoinTrace

#print axioms PlaneTranslateCertificate.SignedJoinTrace.specimen323_excludes_92_780_1297_33
#print axioms PlaneTranslateCertificate.SignedJoinTrace.specimen323_excludes_92_624_112_1129
