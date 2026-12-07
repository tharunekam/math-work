import NineGramPencil

namespace Erdos132.NineIntegralGram397
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 397. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa622e164d315aa592ab29b23488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-13:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz4 : v 4 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 6) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 2-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 3-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 4-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 4) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 2-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 4-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 4-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 3-v 4) (v 2+v 4-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 2+v 0-v 5) (v 2+v 3-v 4) (v 2+v 4-v 5)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 4-v 2) (v 1+v 4-v 5) (v 2+v 0-v 5) (v 2+v 4-v 1) (v 2+v 4-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 2+v 1-v 4) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 2+v 1-v 4) (v 2+v 2-v 2) (v 2+v 4-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 2-v 2) (v 2+v 4-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 5) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 1-v 4) (v 2+v 3-v 4) (v 2+v 4-v 1)=0 at m22
  simp only [cofactor,zero] at m22
  have m24 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 2-v 4) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 4-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 2-v 4) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 4-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 4-v 3)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 4-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 5-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 5-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 5-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 4) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 4-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m34 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 4-v 3)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 2 5 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 5) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 4-v 3)=0 at m35
  simp only [cofactor,zero] at m35
  have m37 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 5) (v 3+v 1-v 4) (v 3+v 3-v 8)=0 at m37
  simp only [cofactor,zero] at m37
  have m41 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 4-v 1)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 5-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 5-v 1) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 5-v 4)=0 at m42
  simp only [cofactor,zero] at m42
  have c1 : ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (960:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 4) = 0 := by
      linear_combination (108:ℝ)*m0 + (11:ℝ)*m1 + (240:ℝ)*m2 + (-129:ℝ)*m3 + (-702:ℝ)*m4 + (805:ℝ)*m5 + (336:ℝ)*m6 + (841:ℝ)*m7 + (-2476:ℝ)*m8 + (336:ℝ)*m9 + (437:ℝ)*m10 + (153:ℝ)*m11 + (-336:ℝ)*m12 + (2160:ℝ)*m13 + (813:ℝ)*m14 + (-52:ℝ)*m15 + (96:ℝ)*m16 + (22:ℝ)*m17 + (-22:ℝ)*m18 + (96:ℝ)*m19 + (-428:ℝ)*m20 + (110:ℝ)*m21 + (-96:ℝ)*m22 + (-130:ℝ)*m26 + (-480:ℝ)*m27 + (480:ℝ)*m28 + (240:ℝ)*m30 + (-110:ℝ)*m31 + (-480:ℝ)*m34 + (480:ℝ)*m35 + (480:ℝ)*m37
    by_contra bad
    exact (mul_ne_zero (by norm_num : (960:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (1920:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 4) = 0 := by
      linear_combination (9924:ℝ)*m0 + (-15227:ℝ)*m1 + (19920:ℝ)*m2 + (6033:ℝ)*m3 + (-22626:ℝ)*m4 + (31115:ℝ)*m5 + (19248:ℝ)*m6 + (35303:ℝ)*m7 + (-110468:ℝ)*m8 + (19248:ℝ)*m9 + (571:ℝ)*m10 + (-5241:ℝ)*m11 + (-19248:ℝ)*m12 + (92880:ℝ)*m13 + (19779:ℝ)*m14 + (3364:ℝ)*m15 + (-672:ℝ)*m16 + (2186:ℝ)*m17 + (-2426:ℝ)*m18 + (-672:ℝ)*m19 + (-724:ℝ)*m20 + (7330:ℝ)*m21 + (672:ℝ)*m22 + (1920:ℝ)*m24 + (-2400:ℝ)*m25 + (-12590:ℝ)*m26 + (3360:ℝ)*m27 + (-3360:ℝ)*m28 + (-2880:ℝ)*m29 + (17040:ℝ)*m30 + (-7330:ℝ)*m31 + (3360:ℝ)*m34 + (-3360:ℝ)*m35 + (-3360:ℝ)*m37 + (2880:ℝ)*m41 + (2880:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1920:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c3 : ((-13:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (960:ℝ)*(((-13:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 4) = 0 := by
      linear_combination (3684:ℝ)*m0 + (-8137:ℝ)*m1 + (14640:ℝ)*m2 + (4443:ℝ)*m3 + (-14166:ℝ)*m4 + (18745:ℝ)*m5 + (11568:ℝ)*m6 + (20173:ℝ)*m7 + (-75508:ℝ)*m8 + (11568:ℝ)*m9 + (2921:ℝ)*m10 + (-8331:ℝ)*m11 + (-8688:ℝ)*m12 + (59760:ℝ)*m13 + (17409:ℝ)*m14 + (2324:ℝ)*m15 + (-192:ℝ)*m16 + (1486:ℝ)*m17 + (-1606:ℝ)*m18 + (-192:ℝ)*m19 + (-1724:ℝ)*m20 + (5630:ℝ)*m21 + (192:ℝ)*m22 + (960:ℝ)*m24 + (-1200:ℝ)*m25 + (-11890:ℝ)*m26 + (960:ℝ)*m27 + (-3840:ℝ)*m28 + (-1440:ℝ)*m29 + (13200:ℝ)*m30 + (-2750:ℝ)*m31 + (2880:ℝ)*m32 + (960:ℝ)*m34 + (-960:ℝ)*m35 + (-960:ℝ)*m37 + (1440:ℝ)*m41 + (1440:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (960:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c4 : ((-4:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (384:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 4) = 0 := by
      linear_combination (-636:ℝ)*m0 + (293:ℝ)*m1 + (-1200:ℝ)*m2 + (177:ℝ)*m3 + (2142:ℝ)*m4 + (-917:ℝ)*m5 + (-1104:ℝ)*m6 + (-1721:ℝ)*m7 + (3644:ℝ)*m8 + (-1104:ℝ)*m9 + (155:ℝ)*m10 + (-1113:ℝ)*m11 + (1104:ℝ)*m12 + (-5040:ℝ)*m13 + (-861:ℝ)*m14 + (-28:ℝ)*m15 + (96:ℝ)*m16 + (202:ℝ)*m17 + (-250:ℝ)*m18 + (96:ℝ)*m19 + (-596:ℝ)*m20 + (290:ℝ)*m21 + (-96:ℝ)*m22 + (384:ℝ)*m24 + (-480:ℝ)*m25 + (338:ℝ)*m26 + (-480:ℝ)*m27 + (480:ℝ)*m28 + (-576:ℝ)*m29 + (-624:ℝ)*m30 + (-290:ℝ)*m31 + (-480:ℝ)*m34 + (480:ℝ)*m35 + (480:ℝ)*m37 + (576:ℝ)*m41 + (576:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (384:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
    have vanishes : (960:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 5)*v 0*v 4) = 0 := by
      linear_combination (-1068:ℝ)*m0 + (2819:ℝ)*m1 + (-8400:ℝ)*m2 + (-201:ℝ)*m3 + (9522:ℝ)*m4 + (-8915:ℝ)*m5 + (-8016:ℝ)*m6 + (-11951:ℝ)*m7 + (35996:ℝ)*m8 + (-8016:ℝ)*m9 + (413:ℝ)*m10 + (-2823:ℝ)*m11 + (8016:ℝ)*m12 + (-38160:ℝ)*m13 + (-5163:ℝ)*m14 + (-508:ℝ)*m15 + (384:ℝ)*m16 + (358:ℝ)*m17 + (-478:ℝ)*m18 + (384:ℝ)*m19 + (-1772:ℝ)*m20 + (-10:ℝ)*m21 + (-384:ℝ)*m22 + (960:ℝ)*m24 + (-1200:ℝ)*m25 + (2630:ℝ)*m26 + (-1920:ℝ)*m27 + (1920:ℝ)*m28 + (-1440:ℝ)*m29 + (-4080:ℝ)*m30 + (10:ℝ)*m31 + (-1920:ℝ)*m34 + (1920:ℝ)*m35 + (1920:ℝ)*m37 + (1440:ℝ)*m41 + (1440:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (960:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram397
#print axioms Erdos132.NineIntegralGram397.spectrum
