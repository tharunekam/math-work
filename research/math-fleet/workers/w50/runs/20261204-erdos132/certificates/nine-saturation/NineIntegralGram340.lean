import NineGramPencil

namespace Erdos132.NineIntegralGram340
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 340. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x88c96d80a96288bb152d3aa3288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (12:ℝ)*v 4) = 0 ∧
    ((-7:ℝ)*v 0 + (12:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 3-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 4-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 5-v 2) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 5-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 3-v 1) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 5-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 2+v 0-v 2) (v 2+v 1-v 4) (v 2+v 3-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 1-v 4) (v 2+v 4-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 1-v 4) (v 2+v 2-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 1+v 5-v 2) (v 2+v 0-v 2) (v 2+v 1-v 4) (v 2+v 5-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 3-v 1) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 3-v 5) (v 2+v 4-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 3-v 1) (v 1+v 5-v 2) (v 2+v 0-v 2) (v 2+v 3-v 5) (v 2+v 5-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 4-v 2) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 4-v 4) (v 2+v 2-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 4-v 2) (v 1+v 5-v 2) (v 2+v 0-v 2) (v 2+v 4-v 4) (v 2+v 5-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 5-v 2) (v 2+v 0-v 2) (v 2+v 2-v 2) (v 2+v 5-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 5-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 3-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 3) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 4-v 2) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 4-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 2-v 4) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 2-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 3) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 5-v 2) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 5-v 1)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 4-v 2) (v 2+v 1-v 5) (v 2+v 3-v 5) (v 2+v 4-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 5) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 2-v 4) (v 2+v 1-v 5) (v 2+v 4-v 4) (v 2+v 2-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 5) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 5-v 2) (v 2+v 1-v 5) (v 2+v 4-v 4) (v 2+v 5-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 2-v 5) (v 1+v 3-v 1) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 4-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 2) (v 0+v 4-v 5) (v 0+v 2-v 2) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 1+v 2-v 4) (v 2+v 2-v 8) (v 2+v 4-v 4) (v 2+v 2-v 2)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 2-v 2) (v 0+v 4-v 5) (v 0+v 5-v 4) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 1+v 5-v 2) (v 2+v 2-v 8) (v 2+v 4-v 4) (v 2+v 5-v 1)=0 at m34
  simp only [cofactor,zero] at m34
  have m36 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 1+v 1-v 8)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 1+v 3-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m40 := minor real 1 3 6 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 5) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 4-v 4) (v 4+v 0-v 5) (v 4+v 2-v 4) (v 4+v 4-v 8)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 3 6 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 4+v 0-v 5) (v 4+v 2-v 4) (v 4+v 2-v 1)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 3 6 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 5-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 5-v 1) (v 4+v 0-v 5) (v 4+v 2-v 4) (v 4+v 5-v 2)=0 at m42
  simp only [cofactor,zero] at m42
  have c1 : ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (756:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-16088:ℝ)*m0 + (-7758:ℝ)*m1 + (-126:ℝ)*m2 + (17799:ℝ)*m3 + (10106:ℝ)*m4 + (-3383:ℝ)*m5 + (-478:ℝ)*m6 + (-5964:ℝ)*m7 + (-4352:ℝ)*m8 + (-12649:ℝ)*m9 + (5637:ℝ)*m10 + (-4194:ℝ)*m11 + (-5184:ℝ)*m12 + (1896:ℝ)*m13 + (-1510:ℝ)*m14 + (-10335:ℝ)*m15 + (-2217:ℝ)*m16 + (-4187:ℝ)*m17 + (6101:ℝ)*m18 + (-3872:ℝ)*m19 + (10228:ℝ)*m20 + (-2352:ℝ)*m21 + (2748:ℝ)*m22 + (18453:ℝ)*m23 + (-1437:ℝ)*m24 + (-2052:ℝ)*m25 + (2430:ℝ)*m26 + (6104:ℝ)*m27 + (2430:ℝ)*m28 + (1782:ℝ)*m29 + (-297:ℝ)*m30 + (-297:ℝ)*m31 + (5022:ℝ)*m32 + (-7938:ℝ)*m33 + (-1134:ℝ)*m34 + (756:ℝ)*m36 + (-756:ℝ)*m37 + (2268:ℝ)*m40 + (-2268:ℝ)*m41 + (-4536:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (756:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (3024:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (4850:ℝ)*m0 + (-15597:ℝ)*m1 + (-6867:ℝ)*m2 + (11892:ℝ)*m3 + (-6392:ℝ)*m4 + (10982:ℝ)*m5 + (412:ℝ)*m6 + (6594:ℝ)*m7 + (7316:ℝ)*m8 + (-6272:ℝ)*m9 + (-4332:ℝ)*m10 + (-10413:ℝ)*m11 + (11016:ℝ)*m12 + (-2580:ℝ)*m13 + (-16232:ℝ)*m14 + (-10680:ℝ)*m15 + (-6:ℝ)*m16 + (20660:ℝ)*m17 + (-1496:ℝ)*m18 + (5036:ℝ)*m19 + (-19792:ℝ)*m20 + (-3948:ℝ)*m21 + (-768:ℝ)*m22 + (564:ℝ)*m23 + (5172:ℝ)*m24 + (-8208:ℝ)*m25 + (9720:ℝ)*m26 + (-17528:ℝ)*m27 + (9720:ℝ)*m28 + (7128:ℝ)*m29 + (-1188:ℝ)*m30 + (-1188:ℝ)*m31 + (-7128:ℝ)*m32 + (3024:ℝ)*m36 + (-3024:ℝ)*m37 + (1512:ℝ)*m40 + (-1512:ℝ)*m41 + (1512:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (3024:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (756:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (15856:ℝ)*m0 + (-21636:ℝ)*m1 + (1008:ℝ)*m2 + (15009:ℝ)*m3 + (-8518:ℝ)*m4 + (5251:ℝ)*m5 + (2066:ℝ)*m6 + (6384:ℝ)*m7 + (4696:ℝ)*m8 + (16373:ℝ)*m9 + (-10473:ℝ)*m10 + (-13968:ℝ)*m11 + (324:ℝ)*m12 + (-3972:ℝ)*m13 + (-1198:ℝ)*m14 + (-17229:ℝ)*m15 + (6873:ℝ)*m16 + (1495:ℝ)*m17 + (-4153:ℝ)*m18 + (2944:ℝ)*m19 + (-18092:ℝ)*m20 + (-1848:ℝ)*m21 + (-4020:ℝ)*m22 + (-21417:ℝ)*m23 + (6105:ℝ)*m24 + (-6156:ℝ)*m25 + (7290:ℝ)*m26 + (5768:ℝ)*m27 + (7290:ℝ)*m28 + (5346:ℝ)*m29 + (-891:ℝ)*m30 + (-891:ℝ)*m31 + (-12150:ℝ)*m32 + (7938:ℝ)*m33 + (1134:ℝ)*m34 + (2268:ℝ)*m36 + (-2268:ℝ)*m37 + (-2268:ℝ)*m40 + (2268:ℝ)*m41 + (4536:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (756:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (12:ℝ)*v 4) = 0 := by
    have vanishes : (756:ℝ)*(((-1:ℝ)*v 0 + (12:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (782:ℝ)*m0 + (11457:ℝ)*m1 + (-10269:ℝ)*m2 + (-14541:ℝ)*m3 + (-12098:ℝ)*m4 + (10127:ℝ)*m5 + (-758:ℝ)*m6 + (2814:ℝ)*m7 + (3572:ℝ)*m8 + (-16541:ℝ)*m9 + (3957:ℝ)*m10 + (5949:ℝ)*m11 + (19764:ℝ)*m12 + (5088:ℝ)*m13 + (-20858:ℝ)*m14 + (13269:ℝ)*m15 + (-7971:ℝ)*m16 + (21965:ℝ)*m17 + (-479:ℝ)*m18 + (6908:ℝ)*m19 + (-12844:ℝ)*m20 + (-2436:ℝ)*m21 + (2580:ℝ)*m22 + (17277:ℝ)*m23 + (-1605:ℝ)*m24 + (-2052:ℝ)*m25 + (2430:ℝ)*m26 + (-38192:ℝ)*m27 + (2430:ℝ)*m28 + (1782:ℝ)*m29 + (-297:ℝ)*m30 + (-297:ℝ)*m31 + (5022:ℝ)*m32 + (-7938:ℝ)*m33 + (-1134:ℝ)*m34 + (756:ℝ)*m36 + (-756:ℝ)*m37 + (3780:ℝ)*m40 + (-3780:ℝ)*m41 + (-3024:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (756:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-7:ℝ)*v 0 + (12:ℝ)*v 5) = 0 := by
    have vanishes : (108:ℝ)*(((-7:ℝ)*v 0 + (12:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-982:ℝ)*m0 + (-8307:ℝ)*m1 + (423:ℝ)*m2 + (9543:ℝ)*m3 + (1546:ℝ)*m4 + (371:ℝ)*m5 + (574:ℝ)*m6 + (438:ℝ)*m7 + (-460:ℝ)*m8 + (1747:ℝ)*m9 + (-1659:ℝ)*m10 + (-4743:ℝ)*m11 + (-2592:ℝ)*m12 + (-1284:ℝ)*m13 + (130:ℝ)*m14 + (-7683:ℝ)*m15 + (1533:ℝ)*m16 + (-1939:ℝ)*m17 + (529:ℝ)*m18 + (-148:ℝ)*m19 + (-676:ℝ)*m20 + (-708:ℝ)*m21 + (-444:ℝ)*m22 + (-1299:ℝ)*m23 + (1851:ℝ)*m24 + (-2052:ℝ)*m25 + (2430:ℝ)*m26 + (5152:ℝ)*m27 + (2430:ℝ)*m28 + (1782:ℝ)*m29 + (-297:ℝ)*m30 + (-297:ℝ)*m31 + (-2754:ℝ)*m32 + (1134:ℝ)*m33 + (162:ℝ)*m34 + (756:ℝ)*m36 + (-756:ℝ)*m37 + (-108:ℝ)*m40 + (108:ℝ)*m41 + (864:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram340
#print axioms Erdos132.NineIntegralGram340.spectrum
