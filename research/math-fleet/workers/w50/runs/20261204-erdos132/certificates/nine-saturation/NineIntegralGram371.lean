import NineGramPencil

namespace Erdos132.NineIntegralGram371
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 371. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xd440d0024506630c328c40b488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((1:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 4) = 0 ∧
    ((1:ℝ)*v 0 + (1:ℝ)*v 1 + (1:ℝ)*v 5) = 0 ∧
    ((4:ℝ)*v 0^2 + (1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 0-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 0)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 0-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 3-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 1-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 0-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 2-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 1-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 0-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 2) (v 2+v 2-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 1-v 0) (v 2+v 2-v 2) (v 2+v 3-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 2-v 2) (v 2+v 1-v 2)=0 at m18
  simp only [cofactor,zero] at m18
  have m20 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m20
  simp only [cofactor,zero] at m20
  have m22 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 2+v 0-v 2) (v 2+v 1-v 3) (v 2+v 0-v 5)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 2-v 3) (v 2+v 0-v 2) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 2+v 0-v 2) (v 2+v 2-v 2) (v 2+v 0-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 0-v 3) (v 2+v 0-v 2) (v 2+v 3-v 0) (v 2+v 0-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 2+v 0-v 2) (v 2+v 1-v 0) (v 2+v 0-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 2+v 0-v 2) (v 2+v 0-v 5) (v 2+v 2-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m34 := minor real 1 2 4 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 2 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 0-v 5)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 2 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 2+v 1-v 3) (v 2+v 1-v 0) (v 2+v 0-v 5)=0 at m36
  simp only [cofactor,zero] at m36
  have m41 := minor real 1 2 7 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 2-v 0)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 7 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 2-v 5) (v 0+v 2-v 0)=0 at m42
  simp only [cofactor,zero] at m42
  have m45 := minor real 1 4 7 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 1) (v 0+v 0-v 0) (v 0+v 2-v 5) (v 0+v 2-v 0)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 4 7 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 2+v 0-v 2) (v 2+v 0-v 5) (v 2+v 2-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 0)=0 at m46
  simp only [cofactor,zero] at m46
  have c2 : ((1:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (18:ℝ)*(((1:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-4:ℝ)*m1 + (-5:ℝ)*m4 + (-5:ℝ)*m5 + (7:ℝ)*m6 + (-13:ℝ)*m7 + (-28:ℝ)*m8 + (-16:ℝ)*m9 + (52:ℝ)*m10 + (26:ℝ)*m11 + (-1:ℝ)*m12 + (7:ℝ)*m13 + (14:ℝ)*m14 + (33:ℝ)*m15 + (-31:ℝ)*m16 + (10:ℝ)*m17 + (10:ℝ)*m18 + (-10:ℝ)*m20 + (-2:ℝ)*m23 + (-1:ℝ)*m25 + (-11:ℝ)*m26 + (3:ℝ)*m28 + (3:ℝ)*m29 + (6:ℝ)*m30 + (24:ℝ)*m41 + (-6:ℝ)*m42 + (-3:ℝ)*m45 + (-9:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (18:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (18:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-1:ℝ)*m0 + (16:ℝ)*m1 + (-1:ℝ)*m4 + (-1:ℝ)*m5 + (-10:ℝ)*m6 + (20:ℝ)*m7 + (18:ℝ)*m9 + (-30:ℝ)*m10 + (22:ℝ)*m11 + (-32:ℝ)*m12 + (-10:ℝ)*m13 + (12:ℝ)*m14 + (-30:ℝ)*m15 + (24:ℝ)*m16 + (-12:ℝ)*m17 + (-12:ℝ)*m18 + (-6:ℝ)*m25 + (6:ℝ)*m26
    by_contra bad
    exact (mul_ne_zero (by norm_num : (18:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (18:ℝ)*(((-3:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (7:ℝ)*m0 + (12:ℝ)*m1 + (-21:ℝ)*m6 + (29:ℝ)*m7 + (40:ℝ)*m8 + (46:ℝ)*m9 + (-88:ℝ)*m10 + (-6:ℝ)*m11 + (-33:ℝ)*m12 + (-21:ℝ)*m13 + (-14:ℝ)*m14 + (-75:ℝ)*m15 + (55:ℝ)*m16 + (-10:ℝ)*m17 + (-10:ℝ)*m18 + (4:ℝ)*m20 + (8:ℝ)*m23 + (1:ℝ)*m25 + (11:ℝ)*m26 + (-3:ℝ)*m28 + (-3:ℝ)*m29 + (-6:ℝ)*m30 + (-24:ℝ)*m41 + (6:ℝ)*m42 + (3:ℝ)*m45 + (9:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (18:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((1:ℝ)*v 0 + (1:ℝ)*v 1 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (36:ℝ)*(((1:ℝ)*v 0 + (1:ℝ)*v 1 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-4:ℝ)*m0 + (18:ℝ)*m1 + (-27:ℝ)*m4 + (-27:ℝ)*m5 + (36:ℝ)*m6 + (-62:ℝ)*m7 + (-100:ℝ)*m8 + (-58:ℝ)*m9 + (178:ℝ)*m10 + (84:ℝ)*m11 + (6:ℝ)*m12 + (36:ℝ)*m13 + (44:ℝ)*m14 + (102:ℝ)*m15 + (-100:ℝ)*m16 + (40:ℝ)*m17 + (40:ℝ)*m18 + (-46:ℝ)*m20 + (-12:ℝ)*m22 + (-2:ℝ)*m23 + (-18:ℝ)*m24 + (8:ℝ)*m25 + (-32:ℝ)*m26 + (-6:ℝ)*m27 + (6:ℝ)*m28 + (18:ℝ)*m30 + (24:ℝ)*m34 + (-12:ℝ)*m35 + (-12:ℝ)*m36 + (96:ℝ)*m41 + (-60:ℝ)*m42 + (6:ℝ)*m45 + (-18:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c1 : ((4:ℝ)*v 0^2 + (1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
    have vanishes : (18:ℝ)*(((4:ℝ)*v 0^2 + (1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2)*v 0) = 0 := by
      linear_combination (-3:ℝ)*m0 + (10:ℝ)*m1 + (-19:ℝ)*m4 + (-19:ℝ)*m5 + (14:ℝ)*m6 + (-14:ℝ)*m7 + (-122:ℝ)*m8 + (-44:ℝ)*m9 + (170:ℝ)*m10 + (142:ℝ)*m11 + (-20:ℝ)*m12 + (14:ℝ)*m13 + (88:ℝ)*m14 + (102:ℝ)*m15 + (-92:ℝ)*m16 + (14:ℝ)*m17 + (14:ℝ)*m18 + (-41:ℝ)*m20 + (-10:ℝ)*m23 + (-14:ℝ)*m25 + (-28:ℝ)*m26 + (6:ℝ)*m28 + (6:ℝ)*m29 + (30:ℝ)*m30 + (102:ℝ)*m41 + (-30:ℝ)*m42 + (-6:ℝ)*m45 + (-18:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (18:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram371
#print axioms Erdos132.NineIntegralGram371.spectrum
