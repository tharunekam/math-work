import NineGramPencil

namespace Erdos132.NineIntegralGram496
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 496. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x459a69b6968a51bb5b6a9762688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 4-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 5-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 5-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 3-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 5-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 3-v 3) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 3-v 3) (v 1+v 4-v 4) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 4-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 5-v 3) (v 1+v 0-v 1) (v 1+v 3-v 3) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 5-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 3-v 3) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 3-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 4-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 5-v 3) (v 1+v 0-v 1) (v 1+v 2-v 3) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 5-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 5-v 3) (v 1+v 0-v 1) (v 1+v 4-v 4) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 4-v 3) (v 2+v 5-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 4-v 4) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 4-v 3) (v 2+v 3-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 3) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 5-v 2) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 5-v 1) (v 2+v 3-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 5-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 5-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 2-v 3) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 4) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 4-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 5-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 5-v 2) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 5-v 1)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 3-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 1-v 5) (v 2+v 2-v 2) (v 2+v 4-v 3)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 1) (v 0+v 4-v 3) (v 0+v 5-v 3) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 1+v 5-v 2) (v 2+v 1-v 5) (v 2+v 4-v 3) (v 2+v 5-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m32 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 2-v 5) (v 1+v 3-v 3) (v 1+v 4-v 4) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 4-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 5-v 3) (v 1+v 2-v 5) (v 1+v 3-v 3) (v 1+v 5-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 5-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m36 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 5) (v 0+v 4-v 3) (v 0+v 5-v 3) (v 1+v 2-v 5) (v 1+v 4-v 4) (v 1+v 5-v 2) (v 2+v 2-v 8) (v 2+v 4-v 3) (v 2+v 5-v 1)=0 at m36
  simp only [cofactor,zero] at m36
  have m40 := minor real 1 2 6 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 4) (v 4+v 0-v 3) (v 4+v 2-v 3) (v 4+v 4-v 8)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 6 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 3-v 3) (v 1+v 4-v 4) (v 4+v 0-v 3) (v 4+v 3-v 5) (v 4+v 4-v 8)=0 at m41
  simp only [cofactor,zero] at m41
  have m43 := minor real 1 2 6 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 5-v 3) (v 1+v 0-v 1) (v 1+v 4-v 4) (v 1+v 5-v 2) (v 4+v 0-v 3) (v 4+v 4-v 8) (v 4+v 5-v 3)=0 at m43
  simp only [cofactor,zero] at m43
  have c1 : ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (216:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (2394:ℝ)*m0 + (3555:ℝ)*m1 + (-1023:ℝ)*m2 + (372:ℝ)*m3 + (-2215:ℝ)*m4 + (-3388:ℝ)*m5 + (1029:ℝ)*m6 + (69:ℝ)*m7 + (-312:ℝ)*m8 + (311:ℝ)*m9 + (776:ℝ)*m10 + (471:ℝ)*m11 + (648:ℝ)*m12 + (-121:ℝ)*m13 + (3516:ℝ)*m14 + (-612:ℝ)*m15 + (631:ℝ)*m16 + (-36:ℝ)*m17 + (132:ℝ)*m18 + (-1144:ℝ)*m19 + (-663:ℝ)*m20 + (-336:ℝ)*m21 + (-210:ℝ)*m22 + (-1443:ℝ)*m23 + (-1920:ℝ)*m24 + (-582:ℝ)*m25 + (348:ℝ)*m26 + (-1197:ℝ)*m27 + (-3960:ℝ)*m28 + (120:ℝ)*m29 + (198:ℝ)*m30 + (-720:ℝ)*m32 + (180:ℝ)*m33 + (-360:ℝ)*m36 + (108:ℝ)*m40 + (-216:ℝ)*m41 + (-108:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (216:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (108:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-504:ℝ)*m0 + (-1044:ℝ)*m1 + (1428:ℝ)*m2 + (-372:ℝ)*m3 + (298:ℝ)*m4 + (1093:ℝ)*m5 + (-1218:ℝ)*m6 + (-204:ℝ)*m7 + (312:ℝ)*m8 + (472:ℝ)*m9 + (601:ℝ)*m10 + (96:ℝ)*m11 + (-648:ℝ)*m12 + (-95:ℝ)*m13 + (-1005:ℝ)*m14 + (612:ℝ)*m15 + (-334:ℝ)*m16 + (36:ℝ)*m17 + (-132:ℝ)*m18 + (199:ℝ)*m19 + (825:ℝ)*m20 + (930:ℝ)*m21 + (210:ℝ)*m22 + (-447:ℝ)*m23 + (-402:ℝ)*m24 + (150:ℝ)*m25 + (-348:ℝ)*m26 + (333:ℝ)*m27 + (936:ℝ)*m28 + (-120:ℝ)*m29 + (-198:ℝ)*m30 + (720:ℝ)*m32 + (-180:ℝ)*m33 + (360:ℝ)*m36 + (-108:ℝ)*m40 + (216:ℝ)*m41 + (108:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (216:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-5166:ℝ)*m0 + (-6003:ℝ)*m1 + (2703:ℝ)*m2 + (372:ℝ)*m3 + (3347:ℝ)*m4 + (6602:ℝ)*m5 + (-2913:ℝ)*m6 + (-525:ℝ)*m7 + (-312:ℝ)*m8 + (257:ℝ)*m9 + (-1330:ℝ)*m10 + (-15:ℝ)*m11 + (648:ℝ)*m12 + (-1201:ℝ)*m13 + (-5394:ℝ)*m14 + (-612:ℝ)*m15 + (253:ℝ)*m16 + (-36:ℝ)*m17 + (132:ℝ)*m18 + (1178:ℝ)*m19 + (3549:ℝ)*m20 + (2148:ℝ)*m21 + (-210:ℝ)*m22 + (1257:ℝ)*m23 + (2508:ℝ)*m24 + (1146:ℝ)*m25 + (348:ℝ)*m26 + (2259:ℝ)*m27 + (8136:ℝ)*m28 + (120:ℝ)*m29 + (198:ℝ)*m30 + (-720:ℝ)*m32 + (180:ℝ)*m33 + (-360:ℝ)*m36 + (108:ℝ)*m40 + (-216:ℝ)*m41 + (-108:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (216:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (108:ℝ)*(((-13:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-11196:ℝ)*m0 + (-14976:ℝ)*m1 + (5748:ℝ)*m2 + (222:ℝ)*m3 + (8416:ℝ)*m4 + (14611:ℝ)*m5 + (-5484:ℝ)*m6 + (-1608:ℝ)*m7 + (582:ℝ)*m8 + (-104:ℝ)*m9 + (-3161:ℝ)*m10 + (-1092:ℝ)*m11 + (-648:ℝ)*m12 + (-1481:ℝ)*m13 + (-13749:ℝ)*m14 + (-36:ℝ)*m15 + (-838:ℝ)*m16 + (-288:ℝ)*m17 + (408:ℝ)*m18 + (3619:ℝ)*m19 + (5955:ℝ)*m20 + (3414:ℝ)*m21 + (102:ℝ)*m22 + (4305:ℝ)*m23 + (6780:ℝ)*m24 + (2526:ℝ)*m25 + (-294:ℝ)*m26 + (5193:ℝ)*m27 + (17946:ℝ)*m28 + (-336:ℝ)*m29 + (-360:ℝ)*m30 + (72:ℝ)*m32 + (-18:ℝ)*m33 + (36:ℝ)*m36 + (-108:ℝ)*m40 + (216:ℝ)*m41 + (108:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
    have vanishes : (54:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (2043:ℝ)*m0 + (2988:ℝ)*m1 + (-1428:ℝ)*m2 + (372:ℝ)*m3 + (-1513:ℝ)*m4 + (-2956:ℝ)*m5 + (1056:ℝ)*m6 + (366:ℝ)*m7 + (-312:ℝ)*m8 + (-67:ℝ)*m9 + (452:ℝ)*m10 + (228:ℝ)*m11 + (648:ℝ)*m12 + (14:ℝ)*m13 + (2868:ℝ)*m14 + (-612:ℝ)*m15 + (496:ℝ)*m16 + (-36:ℝ)*m17 + (132:ℝ)*m18 + (-766:ℝ)*m19 + (-825:ℝ)*m20 + (-606:ℝ)*m21 + (-210:ℝ)*m22 + (-849:ℝ)*m23 + (-1218:ℝ)*m24 + (-474:ℝ)*m25 + (348:ℝ)*m26 + (-981:ℝ)*m27 + (-3204:ℝ)*m28 + (120:ℝ)*m29 + (198:ℝ)*m30 + (-720:ℝ)*m32 + (180:ℝ)*m33 + (-360:ℝ)*m36 + (108:ℝ)*m40 + (-216:ℝ)*m41 + (-108:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (54:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram496
#print axioms Erdos132.NineIntegralGram496.spectrum
