import NineGramPencil

namespace Erdos132.NineIntegralGram592
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 592. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92476571d88394275a70aa9c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-13:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 4) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 4-v 2)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 5-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 0) (v 2+v 0-v 1) (v 2+v 3-v 0) (v 2+v 4-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 5) (v 2+v 0-v 1) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 2+v 0-v 1) (v 2+v 3-v 0) (v 2+v 2-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 5-v 3) (v 2+v 0-v 1) (v 2+v 3-v 0) (v 2+v 5-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 2-v 4) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 2-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 5-v 3) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 5-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 0) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 4-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 5) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 2-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 5-v 3) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 5-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 1+v 3-v 5) (v 2+v 1-v 3) (v 2+v 4-v 2) (v 2+v 3-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 2-v 4) (v 2+v 1-v 3) (v 2+v 3-v 4) (v 2+v 2-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 5-v 3) (v 2+v 1-v 3) (v 2+v 3-v 4) (v 2+v 5-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 3) (v 0+v 3-v 2) (v 1+v 3-v 2) (v 1+v 4-v 0) (v 1+v 3-v 5) (v 2+v 3-v 0) (v 2+v 4-v 2) (v 2+v 3-v 4)=0 at m21
  unfold cofactor at m21
  have m23 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 3+v 0-v 4) (v 3+v 1-v 2) (v 3+v 3-v 8)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 3+v 0-v 4) (v 3+v 1-v 2) (v 3+v 4-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 4) (v 3+v 1-v 2) (v 3+v 3-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 3+v 0-v 4) (v 3+v 1-v 2) (v 3+v 2-v 5)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 3+v 0-v 4) (v 3+v 1-v 2) (v 3+v 5-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 3+v 0-v 4) (v 3+v 2-v 0) (v 3+v 3-v 8)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 4-v 0) (v 3+v 0-v 4) (v 3+v 2-v 0) (v 3+v 4-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 0) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 4-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 5) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 3-v 3)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 2-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 4-v 0) (v 1+v 3-v 5) (v 3+v 0-v 4) (v 3+v 4-v 4) (v 3+v 3-v 3)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 4-v 0) (v 1+v 2-v 4) (v 3+v 0-v 4) (v 3+v 4-v 4) (v 3+v 2-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 4-v 0) (v 1+v 5-v 3) (v 3+v 0-v 4) (v 3+v 4-v 4) (v 3+v 5-v 4)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 2-v 4) (v 3+v 0-v 4) (v 3+v 3-v 3) (v 3+v 2-v 5)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 5-v 3) (v 3+v 0-v 4) (v 3+v 3-v 3) (v 3+v 5-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 5-v 3) (v 3+v 0-v 4) (v 3+v 2-v 5) (v 3+v 5-v 4)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 0) (v 3+v 1-v 2) (v 3+v 2-v 0) (v 3+v 4-v 4)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 3+v 1-v 2) (v 3+v 2-v 0) (v 3+v 3-v 3)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 2-v 4) (v 3+v 1-v 2) (v 3+v 2-v 0) (v 3+v 2-v 5)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 1+v 3-v 5) (v 3+v 1-v 2) (v 3+v 4-v 4) (v 3+v 3-v 3)=0 at m42
  simp only [cofactor,zero] at m42
  have m48 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 4-v 4) (v 4+v 0-v 3) (v 4+v 3-v 4) (v 4+v 4-v 8)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-13:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (1008:ℝ)*(((-13:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (-9983:ℝ)*m0 + (-46851:ℝ)*m1 + (-19057:ℝ)*m2 + (-76115:ℝ)*m3 + (99301:ℝ)*m4 + (38026:ℝ)*m5 + (19885:ℝ)*m6 + (-36044:ℝ)*m7 + (1366:ℝ)*m8 + (-81662:ℝ)*m9 + (-73086:ℝ)*m10 + (-78054:ℝ)*m11 + (-34356:ℝ)*m12 + (74412:ℝ)*m13 + (-35874:ℝ)*m14 + (-17652:ℝ)*m15 + (-28830:ℝ)*m16 + (45996:ℝ)*m17 + (-2016:ℝ)*m18 + (56718:ℝ)*m19 + (56718:ℝ)*m20 + (31356:ℝ)*m21 + (-5613:ℝ)*m23 + (-30429:ℝ)*m24 + (15264:ℝ)*m25 + (-46836:ℝ)*m26 + (48924:ℝ)*m27 + (-28875:ℝ)*m28 + (8577:ℝ)*m29 + (-29592:ℝ)*m30 + (-30276:ℝ)*m31 + (-18180:ℝ)*m32 + (-20772:ℝ)*m33 + (-26496:ℝ)*m34 + (-21852:ℝ)*m35 + (23904:ℝ)*m36 + (-28260:ℝ)*m37 + (-57132:ℝ)*m38 + (-1008:ℝ)*m39 + (4032:ℝ)*m40 + (1548:ℝ)*m41 + (-6048:ℝ)*m42 + (-3276:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1008:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (36:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (196:ℝ)*m0 + (-1347:ℝ)*m1 + (-1273:ℝ)*m2 + (-3701:ℝ)*m3 + (3901:ℝ)*m4 + (730:ℝ)*m5 + (643:ℝ)*m6 + (-1232:ℝ)*m7 + (502:ℝ)*m8 + (-2894:ℝ)*m9 + (-3282:ℝ)*m10 + (-3498:ℝ)*m11 + (-2028:ℝ)*m12 + (2790:ℝ)*m13 + (-1602:ℝ)*m14 + (-1218:ℝ)*m15 + (-1686:ℝ)*m16 + (1446:ℝ)*m17 + (-72:ℝ)*m18 + (2070:ℝ)*m19 + (2070:ℝ)*m20 + (1296:ℝ)*m21 + (-393:ℝ)*m23 + (-1431:ℝ)*m24 + (882:ℝ)*m25 + (-2268:ℝ)*m26 + (2430:ℝ)*m27 + (-1317:ℝ)*m28 + (531:ℝ)*m29 + (-1080:ℝ)*m30 + (-1296:ℝ)*m31 + (-1044:ℝ)*m32 + (-900:ℝ)*m33 + (-1224:ℝ)*m34 + (-900:ℝ)*m35 + (1296:ℝ)*m36 + (-1224:ℝ)*m37 + (-2736:ℝ)*m38 + (-36:ℝ)*m39 + (144:ℝ)*m40 + (36:ℝ)*m41 + (-216:ℝ)*m42 + (18:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (1008:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (3205:ℝ)*m0 + (-62979:ℝ)*m1 + (-55681:ℝ)*m2 + (-149363:ℝ)*m3 + (164149:ℝ)*m4 + (44914:ℝ)*m5 + (31309:ℝ)*m6 + (-53852:ℝ)*m7 + (21862:ℝ)*m8 + (-127694:ℝ)*m9 + (-135582:ℝ)*m10 + (-140550:ℝ)*m11 + (-81732:ℝ)*m12 + (123300:ℝ)*m13 + (-67122:ℝ)*m14 + (-46380:ℝ)*m15 + (-70158:ℝ)*m16 + (67668:ℝ)*m17 + (-2016:ℝ)*m18 + (93006:ℝ)*m19 + (93006:ℝ)*m20 + (56556:ℝ)*m21 + (-14685:ℝ)*m23 + (-54621:ℝ)*m24 + (29376:ℝ)*m25 + (-91188:ℝ)*m26 + (94284:ℝ)*m27 + (-56091:ℝ)*m28 + (17649:ℝ)*m29 + (-44712:ℝ)*m30 + (-55476:ℝ)*m31 + (-41364:ℝ)*m32 + (-35892:ℝ)*m33 + (-50688:ℝ)*m34 + (-36972:ℝ)*m35 + (49104:ℝ)*m36 + (-53460:ℝ)*m37 + (-107532:ℝ)*m38 + (-1008:ℝ)*m39 + (4032:ℝ)*m40 + (1548:ℝ)*m41 + (-6048:ℝ)*m42 + (1260:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1008:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (504:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (-3109:ℝ)*m0 + (-24717:ℝ)*m1 + (-15767:ℝ)*m2 + (-48073:ℝ)*m3 + (59723:ℝ)*m4 + (19154:ℝ)*m5 + (9035:ℝ)*m6 + (-18628:ℝ)*m7 + (6098:ℝ)*m8 + (-44506:ℝ)*m9 + (-46290:ℝ)*m10 + (-48234:ℝ)*m11 + (-23604:ℝ)*m12 + (43164:ℝ)*m13 + (-23022:ℝ)*m14 + (-11940:ℝ)*m15 + (-19842:ℝ)*m16 + (27516:ℝ)*m17 + (-1008:ℝ)*m18 + (32274:ℝ)*m19 + (32274:ℝ)*m20 + (19764:ℝ)*m21 + (-5403:ℝ)*m23 + (-17955:ℝ)*m24 + (11484:ℝ)*m25 + (-29700:ℝ)*m26 + (33048:ℝ)*m27 + (-16485:ℝ)*m28 + (5679:ℝ)*m29 + (-12960:ℝ)*m30 + (-18684:ℝ)*m31 + (-12132:ℝ)*m32 + (-11196:ℝ)*m33 + (-16920:ℝ)*m34 + (-12276:ℝ)*m35 + (16848:ℝ)*m36 + (-17676:ℝ)*m37 + (-36468:ℝ)*m38 + (-504:ℝ)*m39 + (2016:ℝ)*m40 + (1044:ℝ)*m41 + (-3024:ℝ)*m42 + (1008:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (504:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (216:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (-133:ℝ)*m0 + (-6297:ℝ)*m1 + (-5051:ℝ)*m2 + (-13765:ℝ)*m3 + (15947:ℝ)*m4 + (4766:ℝ)*m5 + (2867:ℝ)*m6 + (-5200:ℝ)*m7 + (1886:ℝ)*m8 + (-12082:ℝ)*m9 + (-12738:ℝ)*m10 + (-13386:ℝ)*m11 + (-7284:ℝ)*m12 + (11676:ℝ)*m13 + (-6486:ℝ)*m14 + (-3996:ℝ)*m15 + (-6114:ℝ)*m16 + (6852:ℝ)*m17 + (-216:ℝ)*m18 + (8802:ℝ)*m19 + (8802:ℝ)*m20 + (5316:ℝ)*m21 + (-1359:ℝ)*m23 + (-5139:ℝ)*m24 + (2856:ℝ)*m25 + (-8436:ℝ)*m26 + (8964:ℝ)*m27 + (-5013:ℝ)*m28 + (1647:ℝ)*m29 + (-4032:ℝ)*m30 + (-4992:ℝ)*m31 + (-3720:ℝ)*m32 + (-3168:ℝ)*m33 + (-4788:ℝ)*m34 + (-3492:ℝ)*m35 + (4560:ℝ)*m36 + (-4884:ℝ)*m37 + (-10092:ℝ)*m38 + (432:ℝ)*m40 + (108:ℝ)*m41 + (-648:ℝ)*m42 + (108:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (216:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram592
#print axioms Erdos132.NineIntegralGram592.spectrum
