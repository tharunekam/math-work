import NineGramPencil

namespace Erdos132.NineIntegralGram050
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 50. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x64935944b45325385951a6da240 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-2:ℝ)*v 1 + (1:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (2:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (-4:ℝ)*v 1 + (2:ℝ)*v 4) = 0 ∧
    ((1:ℝ)*v 0 + (-8:ℝ)*v 1 + (2:ℝ)*v 5) = 0 ∧
    ((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 2-v 2) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 2-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 3-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 3-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 3-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 3) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 2-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 3-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 1) (v 1+v 3-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 0+v 0-v 2) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 1) (v 1+v 3-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 3) (v 0+v 0-v 2) (v 0+v 3-v 1) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 3-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m15 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 3-v 3) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 0-v 2) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 3-v 3)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 2-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 3-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 3-v 3) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 2-v 2) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 2-v 2) (v 2+v 0-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8)=0 at m23
  simp only [cofactor,zero] at m23
  have m25 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 3-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 2+v 0-v 2) (v 2+v 0-v 2) (v 2+v 3-v 1)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 5 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 3-v 5)=0 at m26
  simp only [cofactor,zero] at m26
  have m28 := minor real 1 2 5 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 5 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 3) (v 0+v 0-v 2) (v 0+v 3-v 1) (v 0+v 3-v 1) (v 2+v 0-v 2) (v 2+v 3-v 5) (v 2+v 3-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 5 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 0+v 3-v 1) (v 0+v 3-v 3) (v 2+v 0-v 2) (v 2+v 3-v 5) (v 2+v 3-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m32 := minor real 1 2 5 3 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 3-v 3) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 3-v 1) (v 2+v 1-v 1) (v 2+v 3-v 5) (v 2+v 3-v 1)=0 at m32
  unfold cofactor at m32
  have m34 := minor real 1 2 7 3 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 3+v 1-v 3) (v 3+v 1-v 1) (v 3+v 3-v 8)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 3 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 2-v 8)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 3 5 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 3-v 5)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 3 5 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m41 := minor real 1 3 7 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 3+v 0-v 3) (v 3+v 1-v 3) (v 3+v 3-v 8)=0 at m41
  simp only [cofactor,zero] at m41
  have m44 := minor real 1 3 7 3 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 3-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 3) (v 3+v 1-v 3) (v 3+v 3-v 1) (v 3+v 3-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m51 := minor real 3 7 8 3 7 8
  change cofactor (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 3-v 1) (v 3+v 1-v 3) (v 3+v 3-v 8) (v 3+v 3-v 3) (v 3+v 1-v 1) (v 3+v 3-v 3) (v 3+v 3-v 8)=0 at m51
  simp only [cofactor,zero] at m51
  have c2 : ((-2:ℝ)*v 1 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (4:ℝ)*(((-2:ℝ)*v 1 + (1:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (5:ℝ)*m0 + (17:ℝ)*m2 + (3:ℝ)*m3 + (-16:ℝ)*m4 + (7:ℝ)*m5 + (-7:ℝ)*m6 + (-21:ℝ)*m7 + (28:ℝ)*m8 + (-3:ℝ)*m9 + (-6:ℝ)*m11 + (4:ℝ)*m12 + (4:ℝ)*m15 + (7:ℝ)*m16 + (-28:ℝ)*m17 + (-4:ℝ)*m18 + (-3:ℝ)*m23 + (-8:ℝ)*m25 + (4:ℝ)*m35
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (2:ℝ)*v 3) = 0 := by
    have vanishes : (72:ℝ)*(((-1:ℝ)*v 0 + (2:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (21:ℝ)*m0 + (11:ℝ)*m1 + (60:ℝ)*m2 + (3:ℝ)*m3 + (-70:ℝ)*m4 + (26:ℝ)*m5 + (-65:ℝ)*m6 + (-97:ℝ)*m7 + (162:ℝ)*m8 + (11:ℝ)*m9 + (-5:ℝ)*m10 + (-34:ℝ)*m11 + (32:ℝ)*m12 + (46:ℝ)*m15 + (30:ℝ)*m16 + (-122:ℝ)*m17 + (-24:ℝ)*m18 + (-7:ℝ)*m19 + (4:ℝ)*m20 + (32:ℝ)*m21 + (12:ℝ)*m22 + (-21:ℝ)*m23 + (-4:ℝ)*m25 + (-4:ℝ)*m34 + (12:ℝ)*m35 + (24:ℝ)*m41
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (-4:ℝ)*v 1 + (2:ℝ)*v 4) = 0 := by
    have vanishes : (72:ℝ)*(((-1:ℝ)*v 0 + (-4:ℝ)*v 1 + (2:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (87:ℝ)*m0 + (-11:ℝ)*m1 + (408:ℝ)*m2 + (105:ℝ)*m3 + (-362:ℝ)*m4 + (82:ℝ)*m5 + (-43:ℝ)*m6 + (-227:ℝ)*m7 + (270:ℝ)*m8 + (-119:ℝ)*m9 + (5:ℝ)*m10 + (-470:ℝ)*m11 + (400:ℝ)*m12 + (-46:ℝ)*m15 + (78:ℝ)*m16 + (-310:ℝ)*m17 + (-408:ℝ)*m18 + (7:ℝ)*m19 + (-4:ℝ)*m20 + (112:ℝ)*m21 + (-12:ℝ)*m22 + (-87:ℝ)*m23 + (-140:ℝ)*m25 + (4:ℝ)*m34 + (60:ℝ)*m35 + (-24:ℝ)*m41
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((1:ℝ)*v 0 + (-8:ℝ)*v 1 + (2:ℝ)*v 5) = 0 := by
    have vanishes : (24:ℝ)*(((1:ℝ)*v 0 + (-8:ℝ)*v 1 + (2:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (30:ℝ)*m0 + (-32:ℝ)*m1 + (117:ℝ)*m2 + (81:ℝ)*m3 + (-158:ℝ)*m4 + (10:ℝ)*m5 + (23:ℝ)*m6 + (-5:ℝ)*m7 + (-24:ℝ)*m8 + (-125:ℝ)*m9 + (11:ℝ)*m10 + (-314:ℝ)*m11 + (280:ℝ)*m12 + (6:ℝ)*m13 + (-130:ℝ)*m15 + (6:ℝ)*m16 + (-10:ℝ)*m17 + (-300:ℝ)*m18 + (28:ℝ)*m19 + (-4:ℝ)*m20 + (64:ℝ)*m21 + (-12:ℝ)*m22 + (-30:ℝ)*m23 + (-8:ℝ)*m25 + (6:ℝ)*m26 + (-42:ℝ)*m28 + (-6:ℝ)*m29 + (-6:ℝ)*m30 + (-12:ℝ)*m32 + (4:ℝ)*m34 + (24:ℝ)*m35 + (-12:ℝ)*m36 + (12:ℝ)*m37 + (-24:ℝ)*m41
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c1 : ((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2) = 0 := by
    have vanishes : (24:ℝ)*(((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2)*v 1) = 0 := by
      linear_combination (29:ℝ)*m0 + (21:ℝ)*m1 + (102:ℝ)*m2 + (3:ℝ)*m3 + (-106:ℝ)*m4 + (36:ℝ)*m5 + (-53:ℝ)*m6 + (-105:ℝ)*m7 + (158:ℝ)*m8 + (15:ℝ)*m9 + (5:ℝ)*m10 + (-106:ℝ)*m11 + (72:ℝ)*m12 + (-24:ℝ)*m13 + (58:ℝ)*m15 + (48:ℝ)*m16 + (-158:ℝ)*m17 + (-112:ℝ)*m18 + (-9:ℝ)*m19 + (12:ℝ)*m20 + (64:ℝ)*m21 + (36:ℝ)*m22 + (-29:ℝ)*m23 + (-20:ℝ)*m25 + (-12:ℝ)*m34 + (20:ℝ)*m35 + (-32:ℝ)*m41 + (32:ℝ)*m44 + (24:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero bad nz1)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram050
#print axioms Erdos132.NineIntegralGram050.spectrum
