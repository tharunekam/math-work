import NineGramPencil

namespace Erdos132.NineIntegralGram576
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 576. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24a31aa6550b12a262b15ad4688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-13:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 5) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 4-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 2-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 3-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 5-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 5) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 2) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 5-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 5-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 1+v 4-v 5) (v 2+v 0-v 2) (v 2+v 3-v 1) (v 2+v 4-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 2) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 3-v 1) (v 2+v 3-v 5)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 1+v 5-v 3) (v 2+v 0-v 2) (v 2+v 3-v 1) (v 2+v 5-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 2-v 2) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 4-v 4) (v 2+v 2-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 4-v 4) (v 2+v 3-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 1+v 5-v 3) (v 2+v 0-v 2) (v 2+v 4-v 4) (v 2+v 5-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 5-v 3) (v 2+v 0-v 2) (v 2+v 2-v 2) (v 2+v 5-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 2-v 4) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 0) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 5-v 3) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 5-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 4) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 2+v 1-v 1) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 5) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 2-v 4) (v 2+v 1-v 1) (v 2+v 4-v 4) (v 2+v 2-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m32 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 1-v 1) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 5-v 3) (v 2+v 1-v 1) (v 2+v 2-v 2) (v 2+v 5-v 4)=0 at m33
  simp only [cofactor,zero] at m33
  have m35 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 1+v 4-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 4-v 4)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 2-v 2) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 3-v 4) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 3-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 5-v 1) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 1+v 5-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 5-v 4)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 2) (v 0+v 4-v 5) (v 0+v 3-v 4) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 4-v 4) (v 2+v 3-v 5)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 2) (v 0+v 4-v 5) (v 0+v 5-v 1) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 1+v 5-v 3) (v 2+v 2-v 8) (v 2+v 4-v 4) (v 2+v 5-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m49 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 3+v 0-v 4) (v 3+v 2-v 1) (v 3+v 3-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c1 : ((-7:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (20:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-125:ℝ)*m0 + (-455:ℝ)*m1 + (121:ℝ)*m2 + (758:ℝ)*m3 + (235:ℝ)*m4 + (192:ℝ)*m5 + (-249:ℝ)*m6 + (82:ℝ)*m7 + (252:ℝ)*m8 + (202:ℝ)*m9 + (25:ℝ)*m10 + (-673:ℝ)*m11 + (-749:ℝ)*m12 + (-10:ℝ)*m13 + (10:ℝ)*m14 + (441:ℝ)*m15 + (-443:ℝ)*m16 + (-400:ℝ)*m17 + (156:ℝ)*m18 + (177:ℝ)*m19 + (313:ℝ)*m20 + (-246:ℝ)*m21 + (80:ℝ)*m22 + (10:ℝ)*m23 + (-196:ℝ)*m24 + (445:ℝ)*m26 + (378:ℝ)*m29 + (225:ℝ)*m32 + (410:ℝ)*m33 + (-85:ℝ)*m35 + (-351:ℝ)*m36 + (14:ℝ)*m37 + (-10:ℝ)*m38 + (331:ℝ)*m39 + (38:ℝ)*m40 + (10:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (20:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (20:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-35:ℝ)*m0 + (55:ℝ)*m1 + (-29:ℝ)*m2 + (-52:ℝ)*m3 + (25:ℝ)*m4 + (72:ℝ)*m5 + (-9:ℝ)*m6 + (22:ℝ)*m7 + (-108:ℝ)*m8 + (52:ℝ)*m9 + (25:ℝ)*m10 + (-43:ℝ)*m11 + (31:ℝ)*m12 + (-10:ℝ)*m13 + (10:ℝ)*m14 + (291:ℝ)*m15 + (-113:ℝ)*m16 + (-160:ℝ)*m17 + (66:ℝ)*m18 + (57:ℝ)*m19 + (-17:ℝ)*m20 + (-66:ℝ)*m21 + (200:ℝ)*m22 + (10:ℝ)*m23 + (-76:ℝ)*m24 + (-65:ℝ)*m26 + (18:ℝ)*m29 + (15:ℝ)*m32 + (170:ℝ)*m33 + (5:ℝ)*m35 + (-21:ℝ)*m36 + (14:ℝ)*m37 + (-10:ℝ)*m38 + (61:ℝ)*m39 + (38:ℝ)*m40 + (10:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (20:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-13:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (20:ℝ)*(((-13:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (25:ℝ)*m0 + (-350:ℝ)*m1 + (226:ℝ)*m2 + (1193:ℝ)*m3 + (70:ℝ)*m4 + (-348:ℝ)*m5 + (156:ℝ)*m6 + (-1118:ℝ)*m7 + (1152:ℝ)*m8 + (82:ℝ)*m9 + (-5:ℝ)*m10 + (-58:ℝ)*m11 + (-644:ℝ)*m12 + (20:ℝ)*m13 + (-20:ℝ)*m14 + (-2304:ℝ)*m15 + (202:ℝ)*m16 + (620:ℝ)*m17 + (-114:ℝ)*m18 + (-543:ℝ)*m19 + (418:ℝ)*m20 + (-156:ℝ)*m21 + (-1240:ℝ)*m22 + (160:ℝ)*m23 + (194:ℝ)*m24 + (370:ℝ)*m26 + (1188:ℝ)*m29 + (90:ℝ)*m32 + (-640:ℝ)*m33 + (-370:ℝ)*m35 + (-306:ℝ)*m36 + (-136:ℝ)*m37 + (20:ℝ)*m38 + (526:ℝ)*m39 + (-292:ℝ)*m40 + (-20:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (20:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (20:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-185:ℝ)*m0 + (655:ℝ)*m1 + (-317:ℝ)*m2 + (-1216:ℝ)*m3 + (-5:ℝ)*m4 + (516:ℝ)*m5 + (3:ℝ)*m6 + (436:ℝ)*m7 + (-1044:ℝ)*m8 + (16:ℝ)*m9 + (145:ℝ)*m10 + (71:ℝ)*m11 + (793:ℝ)*m12 + (-40:ℝ)*m13 + (40:ℝ)*m14 + (2313:ℝ)*m15 + (-539:ℝ)*m16 + (-1060:ℝ)*m17 + (588:ℝ)*m18 + (411:ℝ)*m19 + (-341:ℝ)*m20 + (-138:ℝ)*m21 + (1670:ℝ)*m22 + (-50:ℝ)*m23 + (-478:ℝ)*m24 + (-695:ℝ)*m26 + (-396:ℝ)*m29 + (-45:ℝ)*m32 + (1100:ℝ)*m33 + (155:ℝ)*m35 + (207:ℝ)*m36 + (92:ℝ)*m37 + (-40:ℝ)*m38 + (-17:ℝ)*m39 + (224:ℝ)*m40 + (40:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (20:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
    have vanishes : (20:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (295:ℝ)*m0 + (10:ℝ)*m1 + (64:ℝ)*m2 + (-103:ℝ)*m3 + (-110:ℝ)*m4 + (-312:ℝ)*m5 + (264:ℝ)*m6 + (-362:ℝ)*m7 + (558:ℝ)*m8 + (-152:ℝ)*m9 + (-95:ℝ)*m10 + (338:ℝ)*m11 + (184:ℝ)*m12 + (20:ℝ)*m13 + (-20:ℝ)*m14 + (-1206:ℝ)*m15 + (418:ℝ)*m16 + (620:ℝ)*m17 + (-96:ℝ)*m18 + (-237:ℝ)*m19 + (22:ℝ)*m20 + (96:ℝ)*m21 + (-790:ℝ)*m22 + (70:ℝ)*m23 + (266:ℝ)*m24 + (10:ℝ)*m26 + (252:ℝ)*m29 + (-90:ℝ)*m32 + (-640:ℝ)*m33 + (-100:ℝ)*m35 + (36:ℝ)*m36 + (-64:ℝ)*m37 + (20:ℝ)*m38 + (4:ℝ)*m39 + (-148:ℝ)*m40 + (-20:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (20:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram576
#print axioms Erdos132.NineIntegralGram576.spectrum
