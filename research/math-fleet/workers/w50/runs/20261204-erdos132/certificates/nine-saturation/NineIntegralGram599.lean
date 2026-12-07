import NineGramPencil

namespace Erdos132.NineIntegralGram599
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 599. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92446b211961554462aa935c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-13:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 3-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 4-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 3-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 5-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 5-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 1) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 1-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 2-v 2) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 2-v 2) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 5-v 4) (v 1+v 0-v 1) (v 1+v 2-v 2) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 1) (v 1+v 0-v 1) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 1-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 3-v 4) (v 2+v 4-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 3-v 4) (v 2+v 3-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 5-v 4) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 3-v 4) (v 2+v 5-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 1) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 3-v 4) (v 2+v 1-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 4-v 2) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 4-v 5) (v 2+v 3-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 5-v 4) (v 1+v 0-v 1) (v 1+v 4-v 2) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 4-v 5) (v 2+v 5-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 1-v 1) (v 1+v 0-v 1) (v 1+v 4-v 2) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 4-v 5) (v 2+v 1-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 5-v 4) (v 1+v 0-v 1) (v 1+v 3-v 5) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 3-v 4) (v 2+v 5-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 4-v 2) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 5) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 5-v 2) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 1-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 1-v 2) (v 2+v 3-v 4) (v 2+v 4-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 3-v 5) (v 2+v 1-v 2) (v 2+v 3-v 4) (v 2+v 3-v 4)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 5-v 2) (v 2+v 1-v 2) (v 2+v 3-v 4) (v 2+v 5-v 1)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 1-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 2+v 1-v 2) (v 2+v 3-v 4) (v 2+v 1-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m36 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 2) (v 3+v 1-v 4) (v 3+v 3-v 8)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 3+v 0-v 2) (v 3+v 1-v 4) (v 3+v 4-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 2) (v 3+v 1-v 4) (v 3+v 3-v 1)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 5-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 5-v 2) (v 3+v 0-v 2) (v 3+v 1-v 4) (v 3+v 5-v 3)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 1) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 2) (v 3+v 1-v 4) (v 3+v 1-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m44 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 1) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 1-v 5)=0 at m44
  simp only [cofactor,zero] at m44
  have c1 : ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (24:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (124:ℝ)*m0 + (116:ℝ)*m1 + (-202:ℝ)*m2 + (-112:ℝ)*m3 + (30:ℝ)*m4 + (116:ℝ)*m5 + (76:ℝ)*m7 + (-76:ℝ)*m9 + (140:ℝ)*m10 + (33:ℝ)*m11 + (71:ℝ)*m13 + (-100:ℝ)*m14 + (33:ℝ)*m15 + (38:ℝ)*m16 + (-148:ℝ)*m17 + (-71:ℝ)*m18 + (-12:ℝ)*m19 + (36:ℝ)*m20 + (-96:ℝ)*m21 + (36:ℝ)*m22 + (36:ℝ)*m23 + (-72:ℝ)*m24 + (-120:ℝ)*m25 + (-72:ℝ)*m26 + (-180:ℝ)*m27 + (-124:ℝ)*m36 + (-24:ℝ)*m37 + (120:ℝ)*m38 + (136:ℝ)*m40 + (-8:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (48:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (704:ℝ)*m0 + (316:ℝ)*m1 + (-914:ℝ)*m2 + (-248:ℝ)*m3 + (150:ℝ)*m4 + (-116:ℝ)*m5 + (144:ℝ)*m6 + (356:ℝ)*m7 + (-216:ℝ)*m8 + (-428:ℝ)*m9 + (1012:ℝ)*m10 + (165:ℝ)*m11 + (72:ℝ)*m12 + (235:ℝ)*m13 + (-404:ℝ)*m14 + (165:ℝ)*m15 + (70:ℝ)*m16 + (-644:ℝ)*m17 + (-307:ℝ)*m18 + (-492:ℝ)*m19 + (180:ℝ)*m20 + (-48:ℝ)*m21 + (180:ℝ)*m22 + (180:ℝ)*m23 + (-360:ℝ)*m24 + (-456:ℝ)*m25 + (-360:ℝ)*m26 + (-900:ℝ)*m27 + (-416:ℝ)*m36 + (-48:ℝ)*m37 + (384:ℝ)*m38 + (512:ℝ)*m40 + (-64:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-13:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (12:ℝ)*(((-13:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (38:ℝ)*m0 + (388:ℝ)*m1 + (130:ℝ)*m2 + (-392:ℝ)*m3 + (-12:ℝ)*m4 + (766:ℝ)*m5 + (-180:ℝ)*m6 + (-94:ℝ)*m7 + (270:ℝ)*m8 + (184:ℝ)*m9 + (4:ℝ)*m10 + (57:ℝ)*m11 + (-90:ℝ)*m12 + (145:ℝ)*m13 + (100:ℝ)*m14 + (57:ℝ)*m15 + (88:ℝ)*m16 + (76:ℝ)*m17 + (-55:ℝ)*m18 + (588:ℝ)*m19 + (-36:ℝ)*m20 + (-480:ℝ)*m21 + (-36:ℝ)*m22 + (-36:ℝ)*m23 + (72:ℝ)*m24 + (-456:ℝ)*m25 + (72:ℝ)*m26 + (180:ℝ)*m27 + (-398:ℝ)*m36 + (-156:ℝ)*m37 + (438:ℝ)*m38 + (108:ℝ)*m39 + (386:ℝ)*m40 + (80:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-7:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (24:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (412:ℝ)*m0 + (404:ℝ)*m1 + (-958:ℝ)*m2 + (-328:ℝ)*m3 + (498:ℝ)*m4 + (404:ℝ)*m5 + (288:ℝ)*m6 + (1300:ℝ)*m7 + (-432:ℝ)*m8 + (-1444:ℝ)*m9 + (356:ℝ)*m10 + (51:ℝ)*m11 + (144:ℝ)*m12 + (485:ℝ)*m13 + (-604:ℝ)*m14 + (51:ℝ)*m15 + (434:ℝ)*m16 + (-148:ℝ)*m17 + (-629:ℝ)*m18 + (-1020:ℝ)*m19 + (252:ℝ)*m20 + (264:ℝ)*m21 + (252:ℝ)*m22 + (252:ℝ)*m23 + (-504:ℝ)*m24 + (-840:ℝ)*m25 + (-504:ℝ)*m26 + (-1260:ℝ)*m27 + (-700:ℝ)*m36 + (-168:ℝ)*m37 + (696:ℝ)*m38 + (712:ℝ)*m40 + (-8:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
    have vanishes : (6:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (91:ℝ)*m0 + (122:ℝ)*m1 + (-196:ℝ)*m2 + (-106:ℝ)*m3 + (75:ℝ)*m4 + (95:ℝ)*m5 + (18:ℝ)*m6 + (241:ℝ)*m7 + (-27:ℝ)*m8 + (-250:ℝ)*m9 + (92:ℝ)*m10 + (-12:ℝ)*m11 + (9:ℝ)*m12 + (95:ℝ)*m13 + (-76:ℝ)*m14 + (-12:ℝ)*m15 + (107:ℝ)*m16 + (-88:ℝ)*m17 + (-104:ℝ)*m18 + (-84:ℝ)*m19 + (36:ℝ)*m20 + (-24:ℝ)*m21 + (36:ℝ)*m22 + (36:ℝ)*m23 + (-72:ℝ)*m24 + (-120:ℝ)*m25 + (-72:ℝ)*m26 + (-180:ℝ)*m27 + (-109:ℝ)*m36 + (-24:ℝ)*m37 + (111:ℝ)*m38 + (103:ℝ)*m40 + (4:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram599
#print axioms Erdos132.NineIntegralGram599.spectrum
