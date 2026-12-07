import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

open scoped BigOperators

namespace Erdos203Work.DilatedRows

/-- Multiplying every residue by d covers precisely when the rows with periods
coprime to d already cover. Residue classes are considered on the naturals. -/
theorem cover_iff {ι : Type*} (rows : Finset ι) (a period : ι → ℕ) (d : ℕ) :
    (∀ y : ℕ, ∃ i ∈ rows, y ≡ d * a i [MOD period i]) ↔
    (∀ x : ℕ, ∃ i ∈ rows, d.Coprime (period i) ∧ x ≡ a i [MOD period i]) := by
  classical
  let kept := rows.filter (fun i => d.Coprime (period i))
  let M := ∏ i ∈ kept, period i
  have co : d.Coprime M :=
    Nat.coprime_prod_right_iff.mpr (fun i hi => (Finset.mem_filter.mp hi).2)
  have divides (i : ι) (hi : i ∈ rows) (hc : d.Coprime (period i)) : period i ∣ M :=
    Finset.dvd_prod_of_mem period (Finset.mem_filter.mpr ⟨hi, hc⟩ : i ∈ kept)
  constructor
  · intro dilated x
    obtain ⟨y, hy1, hyx⟩ := Nat.chineseRemainder co 1 (d * x)
    obtain ⟨i, hi, hy⟩ := dilated y
    let g := d.gcd (period i)
    have gone : 1 ≡ 0 [MOD g] := calc
      1 ≡ y [MOD g] := hy1.symm.of_dvd (Nat.gcd_dvd_left _ _)
      _ ≡ d * a i [MOD g] := hy.of_dvd (Nat.gcd_dvd_right _ _)
      _ ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
    have hc : d.Coprime (period i) := Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp gone)
    exact ⟨i, hi, hc, Nat.ModEq.cancel_left_of_coprime hc.symm
      ((hyx.symm.of_dvd (divides i hi hc)).trans hy)⟩
  · intro original y
    obtain ⟨z, hzd, hzy⟩ := Nat.chineseRemainder co 0 y
    obtain ⟨x, hx⟩ := Nat.modEq_zero_iff_dvd.mp hzd
    obtain ⟨i, hi, hc, hxi⟩ := original x
    refine ⟨i, hi, (hzy.symm.of_dvd (divides i hi hc)).trans ?_⟩
    rw [hx]
    exact hxi.mul_left d

def Covers (rows : List (ℕ × ℕ)) (d : ℕ) : Prop :=
  ∀ y : ℕ, ∃ r ∈ rows.toFinset, y ≡ d * r.1 [MOD r.2]

theorem excludes (rows : List (ℕ × ℕ)) {p d hole : ℕ} (hp : Nat.Prime p)
    (obstruction : ∀ r ∈ rows, ¬ p ∣ r.2 → hole % r.2 ≠ r.1 % r.2)
    (hcover : Covers rows d) : ¬ p ∣ d := by
  intro hpd
  obtain ⟨r, hr, hc, he⟩ :=
    (cover_iff rows.toFinset Prod.fst Prod.snd d).mp hcover hole
  have hpe : ¬ p ∣ r.2 := by
    intro h
    have hdiv := Nat.dvd_gcd hpd h
    rw [hc.gcd_eq_one] at hdiv
    exact hp.not_dvd_one hdiv
  exact obstruction r (List.mem_toFinset.mp hr) hpe he

private def first : List (ℕ × ℕ) :=
  [(0,4), (4,5), (5,8), (2,9), (1,10), (4,11), (3,15), (9,16),
    (3,18), (18,20), (3,22), (23,24), (2,25), (12,25), (14,32), (13,33),
    (14,36), (6,40), (7,44), (22,50), (47,50), (5,55), (38,55), (27,64),
    (54,64), (53,66), (57,66), (26,72), (26,80), (19,88), (41,88), (34,96),
    (66,96), (6,99), (72,99), (7,100), (17,100), (42,100), (45,110), (90,120),
    (76,121), (87,121), (32,125), (107,125), (73,132), (117,132), (67,150), (30,160),
    (70,160), (23,165), (77,198), (161,198), (25,200), (57,200), (67,200), (105,200),
    (53,220), (163,220), (10,240), (130,240), (131,242), (82,250), (127,264), (55,300),
    (175,300), (267,300), (150,320), (133,330), (32,363), (153,363), (274,363), (362,363),
    (99,396), (143,396), (231,396), (293,396), (33,440), (63,440), (83,440), (415,440),
    (435,440), (306,480), (466,480), (219,484), (351,484), (461,484), (182,500), (17,528),
    (185,550), (43,605), (285,605), (538,605), (132,625), (257,625), (507,625), (55,660),
    (75,660), (583,660), (123,704), (299,704), (651,704), (65,726), (307,726), (549,726),
    (35,880), (145,880), (673,880), (241,968), (263,968), (505,968), (593,968), (747,968),
    (193,1056), (721,1056), (165,1100), (295,1100), (385,1100), (515,1100), (845,1100), (1065,1100),
    (175,1210), (382,1250), (632,1250), (563,1320), (483,1452), (967,1452), (2145,2200)]

private def second : List (ℕ × ℕ) :=
  [(1,4), (3,10), (8,18), (31,36), (35,60), (11,72), (22,162), (0,3),
    (10,27), (15,17), (4,54), (26,34), (10,39), (37,39), (29,51), (20,51),
    (26,52), (34,52), (30,52), (104,108), (32,108), (16,81), (7,81), (73,81),
    (24,68), (62,102), (38,102), (16,68), (71,180), (131,180), (79,117), (70,117),
    (61,117), (109,135), (1,135), (100,162), (130,162), (65,153), (119,153), (40,216),
    (148,216), (58,156), (142,156), (94,156), (290,306), (146,306), (2,104), (98,104),
    (22,85), (74,204), (98,204), (2,204), (50,204), (76,324), (208,324), (127,324),
    (209,255), (59,255), (28,270), (212,255), (200,612), (308,612), (380,612), (87,136),
    (82,270), (55,540), (241,351), (106,351), (487,540), (398,408), (376,468), (16,468),
    (268,468), (52,468), (160,468), (554,612), (14,612), (374,612), (23,408), (191,408),
    (110,170), (214,351), (392,459), (79,340), (262,312), (299,340), (339,340), (319,340),
    (19,648), (158,510), (260,510), (416,510), (7,351), (124,351), (343,648), (147,260),
    (179,1020), (959,1020), (207,260), (117,130), (47,260), (107,260), (56,765), (239,1020),
    (67,130), (97,130), (14,459), (68,459), (40,702), (256,702), (850,1404), (1028,1530),
    (779,1020), (716,918), (176,1836), (554,918), (608,1836), (119,1020), (287,390), (527,780),
    (347,390), (647,780), (167,780), (707,780), (194,1224), (191,1080), (551,1080), (911,1080),
    (475,648), (547,648), (115,648), (43,648), (670,936), (511,936), (871,936), (367,936),
    (86,1836), (698,1836), (619,1404), (448,1404), (1384,1404), (1276,1404), (19,680), (499,680),
    (259,680), (311,765), (518,765), (1042,1053), (691,1053), (4126,4212), (1210,2106), (2830,4212),
    (1990,4212), (3610,4212), (694,2106), (835,2808), (1915,2808), (403,2808), (1010,1836), (704,918),
    (398,918), (190,405), (460,810), (730,810), (1735,2808), (46,4212), (961,1170), (151,2340),
    (775,1560), (25,585), (259,2340), (619,1170), (799,4212), (448,1053), (431,520), (925,1170),
    (574,585)]

theorem necessary {d : ℕ} (h₁ : Covers first d) (h₂ : Covers second d) :
    d.Coprime 72930 := by
  have c2 : d.Coprime 2 := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr
    (excludes first (hole := 0) (by decide) (by decide +kernel) h₁)).symm
  have c3 : d.Coprime 3 := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
    (excludes first (hole := 10) (by decide) (by decide +kernel) h₁)).symm
  have c5 : d.Coprime 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
    (excludes first (hole := 1) (by decide) (by decide +kernel) h₁)).symm
  have c11 : d.Coprime 11 := ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr
    (excludes first (hole := 15) (by decide) (by decide +kernel) h₁)).symm
  have c13 : d.Coprime 13 := ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr
    (excludes second (hole := 34) (by decide) (by decide +kernel) h₂)).symm
  have c17 : d.Coprime 17 := ((by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr
    (excludes second (hole := 14) (by decide) (by decide +kernel) h₂)).symm
  exact c2.mul_right (c3.mul_right (c5.mul_right (c11.mul_right (c13.mul_right c17))))

end Erdos203Work.DilatedRows
