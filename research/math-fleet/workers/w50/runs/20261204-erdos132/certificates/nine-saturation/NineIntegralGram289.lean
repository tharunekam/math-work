import NineGramPencil

namespace Erdos132.NineIntegralGram289
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 289. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9123218642d14a36d982c31b088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 0-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 3-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 4-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 1-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 0-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 0-v 2) (v 2+v 3-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 0-v 2) (v 2+v 3-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 3) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 0-v 2) (v 2+v 4-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 0-v 2) (v 2+v 1-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 3-v 3) (v 2+v 3-v 1)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 3-v 3) (v 2+v 4-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 3-v 3) (v 2+v 1-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 4-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 3-v 4) (v 2+v 1-v 3) (v 2+v 0-v 2) (v 2+v 3-v 3)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 3-v 3) (v 2+v 3-v 1)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 1-v 3) (v 2+v 3-v 3) (v 2+v 4-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 2+v 1-v 3) (v 2+v 3-v 3) (v 2+v 1-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 1-v 3) (v 2+v 3-v 1) (v 2+v 4-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 5) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 3-v 4) (v 2+v 2-v 8) (v 2+v 0-v 2) (v 2+v 3-v 3)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 8)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 3-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 3-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 4-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 1-v 4)=0 at m34
  simp only [cofactor,zero] at m34
  have m38 := minor real 1 2 4 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 3-v 2) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 3-v 4)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 4) (v 3+v 1-v 4) (v 3+v 3-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have m43 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 0-v 2) (v 0+v 0-v 0) (v 0+v 2-v 2) (v 0+v 0-v 8)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 0+v 0-v 0) (v 0+v 2-v 2) (v 0+v 3-v 1)=0 at m44
  simp only [cofactor,zero] at m44
  have m46 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 4) (v 0+v 0-v 0) (v 0+v 2-v 2) (v 0+v 4-v 1)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 4 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 3-v 4)=0 at m47
  simp only [cofactor,zero] at m47
  have c1 : ((-4:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (60:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (57:ℝ)*m0 + (-331:ℝ)*m1 + (218:ℝ)*m2 + (-298:ℝ)*m3 + (181:ℝ)*m4 + (-44:ℝ)*m5 + (80:ℝ)*m6 + (77:ℝ)*m7 + (-217:ℝ)*m8 + (217:ℝ)*m9 + (37:ℝ)*m10 + (-482:ℝ)*m11 + (875:ℝ)*m12 + (-1116:ℝ)*m13 + (392:ℝ)*m14 + (419:ℝ)*m15 + (-394:ℝ)*m16 + (-520:ℝ)*m17 + (166:ℝ)*m18 + (-11:ℝ)*m19 + (333:ℝ)*m20 + (-369:ℝ)*m21 + (369:ℝ)*m22 + (-333:ℝ)*m23 + (180:ℝ)*m24 + (-72:ℝ)*m25 + (72:ℝ)*m26 + (-216:ℝ)*m27 + (36:ℝ)*m28 + (-48:ℝ)*m29 + (-80:ℝ)*m30 + (132:ℝ)*m31 + (58:ℝ)*m32 + (-218:ℝ)*m33 + (288:ℝ)*m34 + (36:ℝ)*m38 + (90:ℝ)*m39 + (80:ℝ)*m43 + (-220:ℝ)*m44 + (140:ℝ)*m46 + (30:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (60:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (12:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (6:ℝ)*m0 + (-35:ℝ)*m1 + (10:ℝ)*m2 + (-14:ℝ)*m3 + (5:ℝ)*m4 + (14:ℝ)*m5 + (4:ℝ)*m6 + (7:ℝ)*m7 + (-23:ℝ)*m8 + (23:ℝ)*m9 + (5:ℝ)*m10 + (-52:ℝ)*m11 + (91:ℝ)*m12 + (-108:ℝ)*m13 + (34:ℝ)*m14 + (7:ℝ)*m15 + (-26:ℝ)*m16 + (-62:ℝ)*m17 + (38:ℝ)*m18 + (-19:ℝ)*m19 + (27:ℝ)*m20 + (-27:ℝ)*m21 + (27:ℝ)*m22 + (-27:ℝ)*m23 + (-6:ℝ)*m29 + (-4:ℝ)*m30 + (24:ℝ)*m31 + (8:ℝ)*m32 + (-16:ℝ)*m33 + (24:ℝ)*m34 + (4:ℝ)*m43 + (-20:ℝ)*m44 + (16:ℝ)*m46 + (6:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (60:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-33:ℝ)*m0 + (-121:ℝ)*m1 + (-112:ℝ)*m2 + (92:ℝ)*m3 + (-119:ℝ)*m4 + (286:ℝ)*m5 + (20:ℝ)*m6 + (-73:ℝ)*m7 + (-7:ℝ)*m8 + (7:ℝ)*m9 + (7:ℝ)*m10 + (28:ℝ)*m11 + (95:ℝ)*m12 + (-126:ℝ)*m13 + (-118:ℝ)*m14 + (89:ℝ)*m15 + (-4:ℝ)*m16 + (-310:ℝ)*m17 + (-44:ℝ)*m18 + (49:ℝ)*m19 + (63:ℝ)*m20 + (-99:ℝ)*m21 + (99:ℝ)*m22 + (-63:ℝ)*m23 + (180:ℝ)*m24 + (-72:ℝ)*m25 + (72:ℝ)*m26 + (-216:ℝ)*m27 + (36:ℝ)*m28 + (-48:ℝ)*m29 + (-20:ℝ)*m30 + (12:ℝ)*m31 + (58:ℝ)*m32 + (-98:ℝ)*m33 + (-132:ℝ)*m34 + (36:ℝ)*m38 + (90:ℝ)*m39 + (20:ℝ)*m43 + (-100:ℝ)*m44 + (80:ℝ)*m46 + (30:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (60:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (60:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-123:ℝ)*m0 + (89:ℝ)*m1 + (638:ℝ)*m2 + (-598:ℝ)*m3 + (661:ℝ)*m4 + (-464:ℝ)*m5 + (-40:ℝ)*m6 + (-223:ℝ)*m7 + (203:ℝ)*m8 + (-203:ℝ)*m9 + (-23:ℝ)*m10 + (-2:ℝ)*m11 + (-145:ℝ)*m12 + (324:ℝ)*m13 + (-88:ℝ)*m14 + (299:ℝ)*m15 + (-154:ℝ)*m16 + (440:ℝ)*m17 + (-254:ℝ)*m18 + (109:ℝ)*m19 + (-207:ℝ)*m20 + (171:ℝ)*m21 + (-171:ℝ)*m22 + (207:ℝ)*m23 + (180:ℝ)*m24 + (-72:ℝ)*m25 + (72:ℝ)*m26 + (-216:ℝ)*m27 + (36:ℝ)*m28 + (-48:ℝ)*m29 + (40:ℝ)*m30 + (-108:ℝ)*m31 + (58:ℝ)*m32 + (22:ℝ)*m33 + (-12:ℝ)*m34 + (36:ℝ)*m38 + (90:ℝ)*m39 + (-40:ℝ)*m43 + (20:ℝ)*m44 + (20:ℝ)*m46 + (30:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (60:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (12:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (-30:ℝ)*m0 + (61:ℝ)*m1 + (34:ℝ)*m2 + (-26:ℝ)*m3 + (53:ℝ)*m4 + (-10:ℝ)*m5 + (-8:ℝ)*m6 + (-41:ℝ)*m7 + (37:ℝ)*m8 + (-37:ℝ)*m9 + (-19:ℝ)*m10 + (68:ℝ)*m11 + (-101:ℝ)*m12 + (144:ℝ)*m13 + (-50:ℝ)*m14 + (31:ℝ)*m15 + (-2:ℝ)*m16 + (106:ℝ)*m17 + (-58:ℝ)*m18 + (29:ℝ)*m19 + (-81:ℝ)*m20 + (81:ℝ)*m21 + (-81:ℝ)*m22 + (81:ℝ)*m23 + (-6:ℝ)*m29 + (8:ℝ)*m30 + (-48:ℝ)*m31 + (-16:ℝ)*m32 + (32:ℝ)*m33 + (-48:ℝ)*m34 + (-8:ℝ)*m43 + (4:ℝ)*m44 + (4:ℝ)*m46 + (6:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram289
#print axioms Erdos132.NineIntegralGram289.spectrum
