import NineGramPencil

namespace Erdos132.NineIntegralGram585
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 585. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24144940155202d2a912ab54688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 5) (v 2+v 1-v 1) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 1-v 1) (v 2+v 3-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 5) (v 2+v 1-v 1) (v 2+v 4-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 1-v 1) (v 2+v 2-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 0) (v 2+v 0-v 5) (v 2+v 1-v 1) (v 2+v 5-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 1-v 1) (v 2+v 5-v 0)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 0) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 5-v 0) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 5-v 0)=0 at m10
  simp only [cofactor,zero] at m10
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 3-v 2) (v 2+v 2-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 5-v 0) (v 2+v 0-v 5) (v 2+v 3-v 2) (v 2+v 5-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 3-v 2) (v 2+v 5-v 0)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 0) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 4-v 5) (v 2+v 2-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 0) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 5-v 0) (v 2+v 0-v 5) (v 2+v 4-v 5) (v 2+v 5-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 0) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 4-v 5) (v 2+v 5-v 0)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 5-v 5) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 5-v 0) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 5-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 5-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 5) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 5-v 0) (v 1+v 5-v 2) (v 2+v 0-v 5) (v 2+v 5-v 1) (v 2+v 5-v 0)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 5) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 4-v 0) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 2-v 0) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 5-v 0) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 2-v 0) (v 2+v 1-v 1) (v 2+v 3-v 2) (v 2+v 2-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 5-v 0) (v 2+v 1-v 1) (v 2+v 3-v 2) (v 2+v 5-v 1)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 5-v 2) (v 2+v 1-v 1) (v 2+v 3-v 2) (v 2+v 5-v 0)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 0) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 2-v 0) (v 2+v 1-v 1) (v 2+v 4-v 5) (v 2+v 2-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 0) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 5-v 0) (v 2+v 1-v 1) (v 2+v 4-v 5) (v 2+v 5-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 0) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 5-v 2) (v 2+v 1-v 1) (v 2+v 4-v 5) (v 2+v 5-v 0)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 5-v 2) (v 2+v 1-v 1) (v 2+v 2-v 2) (v 2+v 5-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 4) (v 0+v 4-v 0) (v 1+v 2-v 1) (v 1+v 3-v 5) (v 1+v 4-v 5) (v 2+v 2-v 8) (v 2+v 3-v 2) (v 2+v 4-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m45 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 4+v 0-v 0) (v 4+v 1-v 5) (v 4+v 4-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have c1 : ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (288:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (-1235:ℝ)*m0 + (-288:ℝ)*m1 + (288:ℝ)*m2 + (-1700:ℝ)*m3 + (384:ℝ)*m4 + (1473:ℝ)*m5 + (96:ℝ)*m6 + (-1296:ℝ)*m7 + (-1177:ℝ)*m8 + (1334:ℝ)*m9 + (-4000:ℝ)*m10 + (-144:ℝ)*m12 + (96:ℝ)*m13 + (-96:ℝ)*m14 + (936:ℝ)*m15 + (-1488:ℝ)*m16 + (-336:ℝ)*m17 + (144:ℝ)*m18 + (-779:ℝ)*m19 + (842:ℝ)*m20 + (384:ℝ)*m21 + (-1152:ℝ)*m22 + (1628:ℝ)*m23 + (-928:ℝ)*m24 + (48:ℝ)*m27 + (288:ℝ)*m28 + (384:ℝ)*m29 + (-744:ℝ)*m30 + (-48:ℝ)*m31 + (-1152:ℝ)*m32 + (1164:ℝ)*m33 + (-192:ℝ)*m34 + (96:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (288:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (36:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (374:ℝ)*m0 + (72:ℝ)*m1 + (-72:ℝ)*m2 + (389:ℝ)*m3 + (-96:ℝ)*m4 + (-375:ℝ)*m5 + (-24:ℝ)*m6 + (324:ℝ)*m7 + (337:ℝ)*m8 + (-392:ℝ)*m9 + (1090:ℝ)*m10 + (36:ℝ)*m12 + (-24:ℝ)*m13 + (24:ℝ)*m14 + (-234:ℝ)*m15 + (372:ℝ)*m16 + (84:ℝ)*m17 + (-36:ℝ)*m18 + (206:ℝ)*m19 + (-242:ℝ)*m20 + (-96:ℝ)*m21 + (288:ℝ)*m22 + (-479:ℝ)*m23 + (268:ℝ)*m24 + (-12:ℝ)*m27 + (-72:ℝ)*m28 + (-96:ℝ)*m29 + (186:ℝ)*m30 + (12:ℝ)*m31 + (288:ℝ)*m32 + (-345:ℝ)*m33 + (48:ℝ)*m34 + (-24:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (72:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (1201:ℝ)*m0 + (144:ℝ)*m1 + (-378:ℝ)*m2 + (-2927:ℝ)*m3 + (-696:ℝ)*m4 + (807:ℝ)*m5 + (-228:ℝ)*m6 + (18:ℝ)*m7 + (1796:ℝ)*m8 + (464:ℝ)*m9 + (-1864:ℝ)*m10 + (216:ℝ)*m12 + (-228:ℝ)*m13 + (-60:ℝ)*m14 + (315:ℝ)*m15 + (-174:ℝ)*m16 + (-462:ℝ)*m17 + (558:ℝ)*m18 + (-512:ℝ)*m19 + (764:ℝ)*m20 + (-300:ℝ)*m21 + (-36:ℝ)*m22 + (-1276:ℝ)*m23 + (20:ℝ)*m24 + (-96:ℝ)*m27 + (-252:ℝ)*m28 + (-300:ℝ)*m29 + (219:ℝ)*m30 + (-1002:ℝ)*m31 + (-36:ℝ)*m32 + (-1266:ℝ)*m33 + (96:ℝ)*m34 + (-48:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (288:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (1349:ℝ)*m0 + (288:ℝ)*m1 + (-288:ℝ)*m2 + (-292:ℝ)*m3 + (-528:ℝ)*m4 + (-591:ℝ)*m5 + (-96:ℝ)*m6 + (576:ℝ)*m7 + (1783:ℝ)*m8 + (-1034:ℝ)*m9 + (2032:ℝ)*m10 + (144:ℝ)*m12 + (-96:ℝ)*m13 + (96:ℝ)*m14 + (-360:ℝ)*m15 + (768:ℝ)*m16 + (-96:ℝ)*m17 + (144:ℝ)*m18 + (317:ℝ)*m19 + (-326:ℝ)*m20 + (-384:ℝ)*m21 + (720:ℝ)*m22 + (-1796:ℝ)*m23 + (544:ℝ)*m24 + (-48:ℝ)*m27 + (-288:ℝ)*m28 + (-384:ℝ)*m29 + (456:ℝ)*m30 + (-384:ℝ)*m31 + (720:ℝ)*m32 + (-1524:ℝ)*m33 + (192:ℝ)*m34 + (-96:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (288:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-7:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (72:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (757:ℝ)*m0 + (144:ℝ)*m1 + (-144:ℝ)*m2 + (1246:ℝ)*m3 + (-192:ℝ)*m4 + (-993:ℝ)*m5 + (-48:ℝ)*m6 + (648:ℝ)*m7 + (773:ℝ)*m8 + (-1090:ℝ)*m9 + (2684:ℝ)*m10 + (72:ℝ)*m12 + (-48:ℝ)*m13 + (48:ℝ)*m14 + (-468:ℝ)*m15 + (744:ℝ)*m16 + (168:ℝ)*m17 + (-72:ℝ)*m18 + (637:ℝ)*m19 + (-682:ℝ)*m20 + (-192:ℝ)*m21 + (576:ℝ)*m22 + (-994:ℝ)*m23 + (392:ℝ)*m24 + (-24:ℝ)*m27 + (-144:ℝ)*m28 + (-192:ℝ)*m29 + (372:ℝ)*m30 + (24:ℝ)*m31 + (576:ℝ)*m32 + (-798:ℝ)*m33 + (96:ℝ)*m34 + (-48:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram585
#print axioms Erdos132.NineIntegralGram585.spectrum
