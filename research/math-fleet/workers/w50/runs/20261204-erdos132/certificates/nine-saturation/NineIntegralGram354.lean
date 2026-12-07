import NineGramPencil

namespace Erdos132.NineIntegralGram354
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 354. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa38290182d40ca0218cc0d1488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3) = 0 ∧
    ((1:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-5:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 5) = 0 ∧
    ((4:ℝ)*v 0^2 + (1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 1-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 0-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 2-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 1-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 2-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 0-v 4) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 0-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 2+v 0-v 1) (v 2+v 2-v 1) (v 2+v 0-v 3)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 2-v 2) (v 2+v 1-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 2-v 3) (v 2+v 1-v 0) (v 2+v 2-v 2) (v 2+v 2-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 2+v 2-v 2) (v 2+v 1-v 3) (v 2+v 2-v 1)=0 at m19
  unfold cofactor at m19
  have m20 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 1-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 0-v 5)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 0-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 0-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 0) (v 2+v 0-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 3-v 1) (v 2+v 0-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m32 := minor real 1 2 4 2 3 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 4) (v 2+v 1-v 2) (v 2+v 2-v 2) (v 2+v 0-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m34 := minor real 1 2 4 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 0-v 4) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 2 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 2+v 1-v 2) (v 2+v 1-v 0) (v 2+v 0-v 5)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 2 6 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 2+v 1-v 2) (v 2+v 2-v 0) (v 2+v 0-v 5)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 3 4 8
  change cofactor (v 0+v 2-v 1) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 2-v 0) (v 1+v 2-v 2) (v 1+v 0-v 4) (v 2+v 2-v 2) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m39 := minor real 1 2 4 4 6 8
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 2-v 2) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 0) (v 2+v 0-v 5)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 7 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 0-v 0)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 7 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 0-v 4) (v 3+v 0-v 4) (v 3+v 2-v 1) (v 3+v 0-v 0)=0 at m42
  simp only [cofactor,zero] at m42
  have m44 := minor real 1 4 7 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 5) (v 3+v 0-v 4) (v 3+v 2-v 1) (v 3+v 0-v 0)=0 at m44
  simp only [cofactor,zero] at m44
  have m46 := minor real 1 4 8 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 2+v 0-v 3) (v 2+v 3-v 1) (v 2+v 0-v 5) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 0+v 0-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have c2 : ((-3:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (72:ℝ)*(((-3:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (233:ℝ)*m0 + (-334:ℝ)*m1 + (-112:ℝ)*m2 + (40:ℝ)*m3 + (-161:ℝ)*m4 + (-237:ℝ)*m5 + (44:ℝ)*m6 + (250:ℝ)*m7 + (-136:ℝ)*m9 + (-264:ℝ)*m10 + (124:ℝ)*m11 + (44:ℝ)*m12 + (444:ℝ)*m13 + (-52:ℝ)*m14 + (-88:ℝ)*m15 + (-30:ℝ)*m16 + (-54:ℝ)*m17 + (-10:ℝ)*m18 + (32:ℝ)*m19 + (-40:ℝ)*m20 + (-6:ℝ)*m21 + (-42:ℝ)*m22 + (58:ℝ)*m23 + (48:ℝ)*m24 + (4:ℝ)*m25 + (20:ℝ)*m26 + (6:ℝ)*m27 + (84:ℝ)*m28 + (-42:ℝ)*m29 + (-42:ℝ)*m30 + (-36:ℝ)*m32 + (-6:ℝ)*m34 + (-42:ℝ)*m35 + (36:ℝ)*m36 + (12:ℝ)*m37 + (12:ℝ)*m39 + (-24:ℝ)*m40 + (-24:ℝ)*m41 + (-12:ℝ)*m42 + (12:ℝ)*m44 + (-36:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (6:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (7:ℝ)*m0 + (-10:ℝ)*m1 + (-4:ℝ)*m2 + (3:ℝ)*m3 + (-3:ℝ)*m4 + (-7:ℝ)*m5 + (7:ℝ)*m7 + (-10:ℝ)*m10 + (14:ℝ)*m13 + (-3:ℝ)*m14 + (-4:ℝ)*m15 + (2:ℝ)*m18 + (2:ℝ)*m19 + (-2:ℝ)*m20 + (2:ℝ)*m23 + (-2:ℝ)*m25 + (2:ℝ)*m26
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((1:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (72:ℝ)*(((1:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-221:ℝ)*m0 + (190:ℝ)*m1 + (112:ℝ)*m2 + (8:ℝ)*m3 + (137:ℝ)*m4 + (213:ℝ)*m5 + (-20:ℝ)*m6 + (-178:ℝ)*m7 + (16:ℝ)*m9 + (168:ℝ)*m10 + (-76:ℝ)*m11 + (-20:ℝ)*m12 + (-324:ℝ)*m13 + (4:ℝ)*m14 + (88:ℝ)*m15 + (-42:ℝ)*m16 + (54:ℝ)*m17 + (10:ℝ)*m18 + (-32:ℝ)*m19 + (16:ℝ)*m20 + (6:ℝ)*m21 + (42:ℝ)*m22 + (-34:ℝ)*m23 + (-48:ℝ)*m24 + (-4:ℝ)*m25 + (-20:ℝ)*m26 + (-6:ℝ)*m27 + (-84:ℝ)*m28 + (42:ℝ)*m29 + (42:ℝ)*m30 + (36:ℝ)*m32 + (6:ℝ)*m34 + (42:ℝ)*m35 + (-36:ℝ)*m36 + (-12:ℝ)*m37 + (-12:ℝ)*m39 + (24:ℝ)*m40 + (24:ℝ)*m41 + (12:ℝ)*m42 + (-12:ℝ)*m44 + (36:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-5:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (18:ℝ)*(((-5:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (206:ℝ)*m0 + (-178:ℝ)*m1 + (-82:ℝ)*m2 + (70:ℝ)*m3 + (-113:ℝ)*m4 + (-249:ℝ)*m5 + (41:ℝ)*m6 + (103:ℝ)*m7 + (86:ℝ)*m9 + (-195:ℝ)*m10 + (19:ℝ)*m11 + (41:ℝ)*m12 + (378:ℝ)*m13 + (-100:ℝ)*m14 + (-112:ℝ)*m15 + (42:ℝ)*m16 + (27:ℝ)*m17 + (47:ℝ)*m18 + (17:ℝ)*m19 + (-49:ℝ)*m20 + (30:ℝ)*m21 + (-33:ℝ)*m22 + (13:ℝ)*m23 + (39:ℝ)*m24 + (-71:ℝ)*m25 + (5:ℝ)*m26 + (6:ℝ)*m27 + (57:ℝ)*m28 + (-33:ℝ)*m29 + (-24:ℝ)*m30 + (-18:ℝ)*m32 + (-6:ℝ)*m34 + (-24:ℝ)*m35 + (18:ℝ)*m36 + (12:ℝ)*m37 + (12:ℝ)*m39 + (-6:ℝ)*m40 + (-6:ℝ)*m41 + (6:ℝ)*m42 + (12:ℝ)*m44 + (-18:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (18:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c1 : ((4:ℝ)*v 0^2 + (1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
    have vanishes : (36:ℝ)*(((4:ℝ)*v 0^2 + (1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2)*v 0) = 0 := by
      linear_combination (-347:ℝ)*m0 + (316:ℝ)*m1 + (166:ℝ)*m2 + (-118:ℝ)*m3 + (191:ℝ)*m4 + (429:ℝ)*m5 + (-56:ℝ)*m6 + (-178:ℝ)*m7 + (-128:ℝ)*m9 + (330:ℝ)*m10 + (-40:ℝ)*m11 + (-56:ℝ)*m12 + (-648:ℝ)*m13 + (166:ℝ)*m14 + (214:ℝ)*m15 + (-78:ℝ)*m16 + (-18:ℝ)*m17 + (-62:ℝ)*m18 + (-32:ℝ)*m19 + (70:ℝ)*m20 + (-30:ℝ)*m21 + (42:ℝ)*m22 + (-34:ℝ)*m23 + (-48:ℝ)*m24 + (104:ℝ)*m25 + (-20:ℝ)*m26 + (-6:ℝ)*m27 + (-84:ℝ)*m28 + (42:ℝ)*m29 + (42:ℝ)*m30 + (36:ℝ)*m32 + (6:ℝ)*m34 + (42:ℝ)*m35 + (-36:ℝ)*m36 + (-12:ℝ)*m37 + (-12:ℝ)*m39 + (24:ℝ)*m40 + (24:ℝ)*m41 + (-24:ℝ)*m42 + (-12:ℝ)*m44 + (36:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram354
#print axioms Erdos132.NineIntegralGram354.spectrum
