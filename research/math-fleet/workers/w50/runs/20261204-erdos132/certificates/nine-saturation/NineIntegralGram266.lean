import NineGramPencil

namespace Erdos132.NineIntegralGram266
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 266. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db418ae020868c60c69a419088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-12:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 0-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 1-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 0-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 0) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 0-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 2-v 0) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 2-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 3-v 1)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 0-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 2-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 2+v 0-v 3) (v 2+v 3-v 1) (v 2+v 0-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 0) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 3-v 1) (v 2+v 2-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 0) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 0-v 0) (v 2+v 2-v 4)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 0-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m27 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 3-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 0+v 0-v 2) (v 0+v 2-v 1) (v 0+v 3-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m30 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 3-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 0+v 0-v 2) (v 0+v 3-v 5) (v 0+v 0-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 0) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 0+v 0-v 2) (v 0+v 3-v 5) (v 0+v 2-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m37 := minor real 1 2 4 3 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 0+v 3-v 5)=0 at m37
  unfold cofactor at m37
  have m39 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 2)=0 at m40
  simp only [cofactor,zero] at m40
  have m44 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 0+v 0-v 2) (v 0+v 2-v 1) (v 0+v 3-v 5)=0 at m44
  simp only [cofactor,zero] at m44
  have m46 := minor real 1 3 8 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 4) (v 2+v 0-v 0) (v 2+v 2-v 4) (v 2+v 2-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have c1 : ((-4:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (720:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (1307:ℝ)*m0 + (-1400:ℝ)*m1 + (-3829:ℝ)*m2 + (8699:ℝ)*m3 + (12633:ℝ)*m4 + (-6912:ℝ)*m5 + (240:ℝ)*m6 + (22865:ℝ)*m7 + (-2837:ℝ)*m8 + (-10859:ℝ)*m9 + (360:ℝ)*m10 + (-4562:ℝ)*m11 + (9626:ℝ)*m13 + (-720:ℝ)*m14 + (-12395:ℝ)*m15 + (11320:ℝ)*m16 + (11322:ℝ)*m17 + (-899:ℝ)*m18 + (8106:ℝ)*m20 + (-6740:ℝ)*m21 + (-1890:ℝ)*m22 + (7220:ℝ)*m24 + (-720:ℝ)*m39 + (360:ℝ)*m40 + (-720:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (720:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (720:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (349:ℝ)*m0 + (-580:ℝ)*m1 + (-1103:ℝ)*m2 + (3013:ℝ)*m3 + (4731:ℝ)*m4 + (-2544:ℝ)*m5 + (120:ℝ)*m6 + (7915:ℝ)*m7 + (-979:ℝ)*m8 + (-3793:ℝ)*m9 + (-1594:ℝ)*m11 + (3442:ℝ)*m13 + (-360:ℝ)*m14 + (-4405:ℝ)*m15 + (3920:ℝ)*m16 + (4134:ℝ)*m17 + (-253:ℝ)*m18 + (2982:ℝ)*m20 + (-2440:ℝ)*m21 + (-450:ℝ)*m22 + (2680:ℝ)*m24 + (-360:ℝ)*m39 + (-360:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (720:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (120:ℝ)*(((-7:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (361:ℝ)*m0 + (-340:ℝ)*m1 + (-1007:ℝ)*m2 + (2437:ℝ)*m3 + (3459:ℝ)*m4 + (-1896:ℝ)*m5 + (60:ℝ)*m6 + (6475:ℝ)*m7 + (-811:ℝ)*m8 + (-2977:ℝ)*m9 + (60:ℝ)*m10 + (-1246:ℝ)*m11 + (2638:ℝ)*m13 + (-180:ℝ)*m14 + (-3445:ℝ)*m15 + (3200:ℝ)*m16 + (3186:ℝ)*m17 + (-277:ℝ)*m18 + (2298:ℝ)*m20 + (-1840:ℝ)*m21 + (-570:ℝ)*m22 + (1960:ℝ)*m24 + (-240:ℝ)*m39 + (120:ℝ)*m40 + (-180:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (120:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (144:ℝ)*(((-9:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (823:ℝ)*m0 + (-664:ℝ)*m1 + (-2093:ℝ)*m2 + (4739:ℝ)*m3 + (6529:ℝ)*m4 + (-3704:ℝ)*m5 + (144:ℝ)*m6 + (12481:ℝ)*m7 + (-1453:ℝ)*m8 + (-5731:ℝ)*m9 + (144:ℝ)*m10 + (-2362:ℝ)*m11 + (5122:ℝ)*m13 + (-288:ℝ)*m14 + (-6699:ℝ)*m15 + (6168:ℝ)*m16 + (6130:ℝ)*m17 + (-451:ℝ)*m18 + (4386:ℝ)*m20 + (-3508:ℝ)*m21 + (-1194:ℝ)*m22 + (3700:ℝ)*m24 + (-432:ℝ)*m39 + (216:ℝ)*m40 + (-288:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-12:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (1080:ℝ)*(((-12:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (6281:ℝ)*m0 + (-6050:ℝ)*m1 + (-14857:ℝ)*m2 + (36997:ℝ)*m3 + (54149:ℝ)*m4 + (-30736:ℝ)*m5 + (1080:ℝ)*m6 + (100145:ℝ)*m7 + (-12551:ℝ)*m8 + (-47927:ℝ)*m9 + (2520:ℝ)*m10 + (-20036:ℝ)*m11 + (41348:ℝ)*m13 + (-3240:ℝ)*m14 + (-53925:ℝ)*m15 + (49500:ℝ)*m16 + (50186:ℝ)*m17 + (-4397:ℝ)*m18 + (-360:ℝ)*m19 + (34098:ℝ)*m20 + (-29390:ℝ)*m21 + (-8580:ℝ)*m22 + (240:ℝ)*m23 + (31670:ℝ)*m24 + (-360:ℝ)*m27 + (-1260:ℝ)*m28 + (900:ℝ)*m30 + (-900:ℝ)*m31 + (-540:ℝ)*m32 + (360:ℝ)*m37 + (-3780:ℝ)*m39 + (1620:ℝ)*m40 + (-360:ℝ)*m44 + (-3240:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1080:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram266
#print axioms Erdos132.NineIntegralGram266.spectrum
