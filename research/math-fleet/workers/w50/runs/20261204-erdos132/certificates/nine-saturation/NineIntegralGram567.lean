import NineGramPencil

namespace Erdos132.NineIntegralGram567
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 567. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x48aad3a6461441c11c40a814688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-5:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((1:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((1:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((9:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 4-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 2+v 0-v 1) (v 2+v 3-v 2) (v 2+v 4-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 3-v 2) (v 2+v 2-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 2+v 1-v 0) (v 2+v 3-v 2) (v 2+v 4-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 0) (v 0+v 4-v 2) (v 0+v 2-v 4) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 1+v 2-v 0) (v 2+v 3-v 2) (v 2+v 4-v 0) (v 2+v 2-v 3)=0 at m7
  unfold cofactor at m7
  have m8 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 0) (v 3+v 1-v 4) (v 3+v 3-v 8)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 3+v 0-v 0) (v 3+v 1-v 4) (v 3+v 4-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 3+v 0-v 0) (v 3+v 1-v 4) (v 3+v 2-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 3+v 0-v 0) (v 3+v 1-v 4) (v 3+v 0-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 3+v 0-v 0) (v 3+v 1-v 4) (v 3+v 4-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 4) (v 3+v 0-v 0) (v 3+v 2-v 2) (v 3+v 3-v 8)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 2-v 0) (v 3+v 0-v 0) (v 3+v 2-v 2) (v 3+v 2-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 3) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 3+v 0-v 0) (v 3+v 2-v 2) (v 3+v 0-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 4-v 4) (v 3+v 0-v 0) (v 3+v 2-v 2) (v 3+v 4-v 2)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 3+v 0-v 0) (v 3+v 3-v 8) (v 3+v 4-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 2-v 0) (v 3+v 0-v 0) (v 3+v 3-v 8) (v 3+v 2-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 0-v 3) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 0-v 2) (v 3+v 0-v 0) (v 3+v 3-v 8) (v 3+v 0-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 4-v 4) (v 3+v 0-v 0) (v 3+v 3-v 8) (v 3+v 4-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 4-v 3) (v 1+v 2-v 0) (v 3+v 0-v 0) (v 3+v 4-v 1) (v 3+v 2-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 0-v 3) (v 1+v 0-v 2) (v 1+v 4-v 3) (v 1+v 0-v 2) (v 3+v 0-v 0) (v 3+v 4-v 1) (v 3+v 0-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 3) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 3+v 0-v 0) (v 3+v 2-v 5) (v 3+v 0-v 3)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 4-v 4) (v 3+v 0-v 0) (v 3+v 2-v 5) (v 3+v 4-v 2)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 2-v 0) (v 3+v 1-v 4) (v 3+v 2-v 2) (v 3+v 2-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 3+v 1-v 4) (v 3+v 2-v 2) (v 3+v 0-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 4-v 4) (v 3+v 1-v 4) (v 3+v 2-v 2) (v 3+v 4-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 0) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 2-v 0) (v 3+v 1-v 4) (v 3+v 3-v 8) (v 3+v 2-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m30 := minor real 1 2 4 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 0) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 4) (v 3+v 1-v 4) (v 3+v 3-v 8) (v 3+v 4-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m33 := minor real 1 2 4 4 6 7
  change cofactor (v 0+v 3-v 0) (v 0+v 2-v 4) (v 0+v 0-v 3) (v 1+v 3-v 4) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 3+v 3-v 8) (v 3+v 2-v 5) (v 3+v 0-v 3)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 8 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 4+v 0-v 4) (v 4+v 1-v 4) (v 4+v 4-v 8)=0 at m34
  simp only [cofactor,zero] at m34
  have m41 := minor real 1 4 5 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 0-v 3) (v 3+v 1-v 4) (v 3+v 2-v 5) (v 3+v 0-v 3) (v 4+v 1-v 3) (v 4+v 2-v 3) (v 4+v 0-v 5)=0 at m41
  unfold cofactor at m41
  have m42 := minor real 1 4 5 2 6 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 4-v 4) (v 3+v 1-v 4) (v 3+v 2-v 5) (v 3+v 4-v 2) (v 4+v 1-v 3) (v 4+v 2-v 3) (v 4+v 4-v 2)=0 at m42
  unfold cofactor at m42
  have m48 := minor real 1 4 6 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 0) (v 0+v 2-v 4) (v 3+v 1-v 4) (v 3+v 3-v 8) (v 3+v 2-v 5) (v 2+v 1-v 0) (v 2+v 3-v 5) (v 2+v 2-v 8)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-5:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (24:ℝ)*(((-5:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-4:ℝ)*m0 + (-43:ℝ)*m1 + (27:ℝ)*m2 + (-10:ℝ)*m3 + (27:ℝ)*m4 + (-92:ℝ)*m5 + (24:ℝ)*m6 + (-12:ℝ)*m7 + (8:ℝ)*m8 + (-46:ℝ)*m9 + (37:ℝ)*m10 + (-35:ℝ)*m11 + (-16:ℝ)*m12 + (-34:ℝ)*m13 + (13:ℝ)*m14 + (-7:ℝ)*m15 + (-32:ℝ)*m16 + (-12:ℝ)*m18 + (24:ℝ)*m19 + (12:ℝ)*m20 + (-12:ℝ)*m21 + (24:ℝ)*m22 + (24:ℝ)*m23 + (52:ℝ)*m24 + (16:ℝ)*m26 + (-20:ℝ)*m27 + (24:ℝ)*m28 + (4:ℝ)*m30 + (-12:ℝ)*m33 + (16:ℝ)*m34 + (12:ℝ)*m41 + (12:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((1:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (24:ℝ)*(((1:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (44:ℝ)*m0 + (-25:ℝ)*m1 + (-63:ℝ)*m2 + (-46:ℝ)*m3 + (-51:ℝ)*m4 + (-68:ℝ)*m5 + (-24:ℝ)*m6 + (12:ℝ)*m7 + (-16:ℝ)*m8 + (-58:ℝ)*m9 + (-5:ℝ)*m10 + (-5:ℝ)*m11 + (32:ℝ)*m12 + (2:ℝ)*m13 + (19:ℝ)*m14 + (71:ℝ)*m15 + (-32:ℝ)*m16 + (12:ℝ)*m18 + (-24:ℝ)*m19 + (-12:ℝ)*m20 + (12:ℝ)*m21 + (-24:ℝ)*m22 + (-24:ℝ)*m23 + (76:ℝ)*m24 + (-104:ℝ)*m26 + (4:ℝ)*m27 + (-24:ℝ)*m28 + (124:ℝ)*m30 + (12:ℝ)*m33 + (16:ℝ)*m34 + (-12:ℝ)*m41 + (-12:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((1:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (8:ℝ)*(((1:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (10:ℝ)*m0 + (-14:ℝ)*m2 + (-10:ℝ)*m3 + (-17:ℝ)*m4 + (-8:ℝ)*m5 + (-8:ℝ)*m6 + (4:ℝ)*m7 + (-8:ℝ)*m8 + (-12:ℝ)*m9 + (-5:ℝ)*m10 + (1:ℝ)*m11 + (12:ℝ)*m12 + (4:ℝ)*m13 + (3:ℝ)*m14 + (21:ℝ)*m15 + (4:ℝ)*m18 + (-12:ℝ)*m19 + (-4:ℝ)*m20 + (4:ℝ)*m21 + (-12:ℝ)*m22 + (-8:ℝ)*m23 + (12:ℝ)*m24 + (-28:ℝ)*m26 + (-8:ℝ)*m28 + (32:ℝ)*m30 + (4:ℝ)*m33 + (-4:ℝ)*m41 + (-4:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (24:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-4:ℝ)*m0 + (113:ℝ)*m1 + (-57:ℝ)*m2 + (14:ℝ)*m3 + (-33:ℝ)*m4 + (100:ℝ)*m5 + (-72:ℝ)*m6 + (36:ℝ)*m7 + (-40:ℝ)*m8 + (2:ℝ)*m9 + (-71:ℝ)*m10 + (25:ℝ)*m11 + (32:ℝ)*m12 + (62:ℝ)*m13 + (1:ℝ)*m14 + (101:ℝ)*m15 + (16:ℝ)*m16 + (36:ℝ)*m18 + (-72:ℝ)*m19 + (-36:ℝ)*m20 + (36:ℝ)*m21 + (-72:ℝ)*m22 + (-72:ℝ)*m23 + (4:ℝ)*m24 + (-80:ℝ)*m26 + (28:ℝ)*m27 + (-72:ℝ)*m28 + (100:ℝ)*m30 + (36:ℝ)*m33 + (16:ℝ)*m34 + (-36:ℝ)*m41 + (-36:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((9:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (24:ℝ)*(((9:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (284:ℝ)*m0 + (-421:ℝ)*m1 + (-267:ℝ)*m2 + (-262:ℝ)*m3 + (-375:ℝ)*m4 + (-596:ℝ)*m5 + (108:ℝ)*m6 + (-84:ℝ)*m7 + (-76:ℝ)*m8 + (-382:ℝ)*m9 + (-17:ℝ)*m10 + (-29:ℝ)*m11 + (272:ℝ)*m12 + (-118:ℝ)*m13 + (67:ℝ)*m14 + (287:ℝ)*m15 + (16:ℝ)*m16 + (-24:ℝ)*m17 + (-12:ℝ)*m18 + (-72:ℝ)*m19 + (-60:ℝ)*m20 + (-36:ℝ)*m21 + (-192:ℝ)*m22 + (-48:ℝ)*m23 + (220:ℝ)*m24 + (12:ℝ)*m25 + (-584:ℝ)*m26 + (4:ℝ)*m27 + (-120:ℝ)*m28 + (652:ℝ)*m30 + (60:ℝ)*m33 + (16:ℝ)*m34 + (-60:ℝ)*m41 + (-48:ℝ)*m42 + (-60:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram567
#print axioms Erdos132.NineIntegralGram567.spectrum
