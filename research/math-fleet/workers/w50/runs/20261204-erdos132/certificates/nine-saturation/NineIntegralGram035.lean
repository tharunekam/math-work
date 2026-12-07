import NineGramPencil

namespace Erdos132.NineIntegralGram035
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 35. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x42d0aa755acd6ac0ed4216d2240 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz4 : v 4 ≠ 0 := ne_of_gt (positive real (i := 1) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 1-v 0) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 1-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 2-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 2-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 5) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 3-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 3-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m8 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 5) (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m12 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 5) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m16 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 1-v 0) (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 2-v 5) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 2) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 2-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 3-v 5) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m21 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 2+v 0-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 2) (v 2+v 0-v 2) (v 2+v 0-v 5) (v 2+v 2-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 5) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 3) (v 2+v 0-v 2) (v 2+v 0-v 5) (v 2+v 3-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 5 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 5) (v 2+v 0-v 2) (v 2+v 0-v 5) (v 2+v 3-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 2-v 5) (v 2+v 0-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 5 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 2+v 0-v 2) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 5 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 5) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 3-v 3) (v 2+v 0-v 2) (v 2+v 1-v 3) (v 2+v 3-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 5 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 3-v 5) (v 2+v 0-v 2) (v 2+v 1-v 3) (v 2+v 3-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 5 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 2-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 5 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 5) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 5 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 5 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 2+v 0-v 2) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 5 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 3-v 5) (v 2+v 0-v 2) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 5 2 5 6
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 2-v 5) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 5 2 5 7
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 3-v 5) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 5 2 5 8
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m41 := minor real 1 2 5 5 6 7
  change cofactor (v 0+v 2-v 2) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 0+v 2-v 5) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 5 5 6 8
  change cofactor (v 0+v 2-v 2) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 0+v 2-v 5) (v 0+v 2-v 2) (v 0+v 3-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m42
  simp only [cofactor,zero] at m42
  have m44 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 3 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 5 6 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 5) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 5 6 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 5) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 5 6 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (192:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 4) = 0 := by
      linear_combination (230:ℝ)*m0 + (173:ℝ)*m1 + (-618:ℝ)*m2 + (-78:ℝ)*m3 + (-204:ℝ)*m4 + (-288:ℝ)*m5 + (96:ℝ)*m8 + (-114:ℝ)*m9 + (96:ℝ)*m10 + (-408:ℝ)*m12 + (-36:ℝ)*m13 + (-408:ℝ)*m14 + (179:ℝ)*m16 + (1080:ℝ)*m17 + (-828:ℝ)*m18 + (1044:ℝ)*m21 + (-2448:ℝ)*m22 + (600:ℝ)*m23 + (-408:ℝ)*m24 + (48:ℝ)*m25 + (312:ℝ)*m26 + (408:ℝ)*m27 + (-792:ℝ)*m28 + (216:ℝ)*m29 + (-288:ℝ)*m30 + (-768:ℝ)*m31 + (960:ℝ)*m32 + (-768:ℝ)*m33 + (-2496:ℝ)*m34 + (-1152:ℝ)*m36 + (-1152:ℝ)*m37 + (1152:ℝ)*m42 + (3:ℝ)*m44 + (216:ℝ)*m45 + (-576:ℝ)*m46 + (1152:ℝ)*m47 + (576:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (96:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 4) = 0 := by
      linear_combination (-21:ℝ)*m0 + (-22:ℝ)*m1 + (-76:ℝ)*m2 + (178:ℝ)*m3 + (-70:ℝ)*m4 + (98:ℝ)*m5 + (2:ℝ)*m8 + (-2:ℝ)*m9 + (2:ℝ)*m10 + (-72:ℝ)*m12 + (-172:ℝ)*m13 + (-72:ℝ)*m14 + (-22:ℝ)*m16 + (180:ℝ)*m17 + (-148:ℝ)*m18 + (32:ℝ)*m21 + (-56:ℝ)*m22 + (24:ℝ)*m23 + (-56:ℝ)*m24 + (120:ℝ)*m25 + (-264:ℝ)*m26 + (72:ℝ)*m27 + (24:ℝ)*m28 + (96:ℝ)*m30 + (-88:ℝ)*m31 + (56:ℝ)*m32 + (32:ℝ)*m33 + (-40:ℝ)*m34 + (-96:ℝ)*m35 + (-72:ℝ)*m37 + (-96:ℝ)*m41 + (96:ℝ)*m42 + (72:ℝ)*m45 + (48:ℝ)*m46 + (48:ℝ)*m47 + (-48:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (96:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 4) = 0 := by
      linear_combination (141:ℝ)*m0 + (71:ℝ)*m1 + (-406:ℝ)*m2 + (-212:ℝ)*m3 + (-58:ℝ)*m4 + (-214:ℝ)*m5 + (-22:ℝ)*m8 + (-140:ℝ)*m9 + (-22:ℝ)*m10 + (-288:ℝ)*m12 + (-160:ℝ)*m13 + (-288:ℝ)*m14 + (125:ℝ)*m16 + (1116:ℝ)*m17 + (-640:ℝ)*m18 + (1124:ℝ)*m21 + (-2696:ℝ)*m22 + (816:ℝ)*m23 + (-752:ℝ)*m24 + (-24:ℝ)*m25 + (528:ℝ)*m26 + (288:ℝ)*m27 + (-480:ℝ)*m28 + (216:ℝ)*m29 + (-192:ℝ)*m30 + (-760:ℝ)*m31 + (824:ℝ)*m32 + (-928:ℝ)*m33 + (-2152:ℝ)*m34 + (-96:ℝ)*m35 + (-1152:ℝ)*m36 + (-1224:ℝ)*m37 + (-96:ℝ)*m41 + (1248:ℝ)*m42 + (27:ℝ)*m44 + (288:ℝ)*m45 + (-528:ℝ)*m46 + (1200:ℝ)*m47 + (528:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c4 : ((-4:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (192:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 4) = 0 := by
      linear_combination (166:ℝ)*m0 + (181:ℝ)*m1 + (-474:ℝ)*m2 + (-126:ℝ)*m3 + (-108:ℝ)*m4 + (-288:ℝ)*m5 + (96:ℝ)*m8 + (-162:ℝ)*m9 + (96:ℝ)*m10 + (-216:ℝ)*m12 + (-132:ℝ)*m13 + (-216:ℝ)*m14 + (139:ℝ)*m16 + (1080:ℝ)*m17 + (-732:ℝ)*m18 + (1140:ℝ)*m21 + (-2832:ℝ)*m22 + (792:ℝ)*m23 + (-600:ℝ)*m24 + (48:ℝ)*m25 + (504:ℝ)*m26 + (216:ℝ)*m27 + (-600:ℝ)*m28 + (216:ℝ)*m29 + (-288:ℝ)*m30 + (-768:ℝ)*m31 + (960:ℝ)*m32 + (-768:ℝ)*m33 + (-2496:ℝ)*m34 + (-1152:ℝ)*m36 + (-1152:ℝ)*m37 + (1152:ℝ)*m42 + (-21:ℝ)*m44 + (216:ℝ)*m45 + (-576:ℝ)*m46 + (1152:ℝ)*m47 + (576:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (192:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 4) = 0 := by
      linear_combination (240:ℝ)*m0 + (205:ℝ)*m1 + (-554:ℝ)*m2 + (-106:ℝ)*m3 + (-272:ℝ)*m4 + (-260:ℝ)*m5 + (124:ℝ)*m8 + (-70:ℝ)*m9 + (124:ℝ)*m10 + (-360:ℝ)*m12 + (-188:ℝ)*m13 + (-360:ℝ)*m14 + (187:ℝ)*m16 + (1296:ℝ)*m17 + (-932:ℝ)*m18 + (1156:ℝ)*m21 + (-3040:ℝ)*m22 + (840:ℝ)*m23 + (-520:ℝ)*m24 + (96:ℝ)*m25 + (552:ℝ)*m26 + (360:ℝ)*m27 + (-744:ℝ)*m28 + (216:ℝ)*m29 + (-384:ℝ)*m30 + (-848:ℝ)*m31 + (1168:ℝ)*m32 + (-896:ℝ)*m33 + (-2768:ℝ)*m34 + (-192:ℝ)*m35 + (-1152:ℝ)*m36 + (-1296:ℝ)*m37 + (-192:ℝ)*m41 + (1344:ℝ)*m42 + (-9:ℝ)*m44 + (360:ℝ)*m45 + (-480:ℝ)*m46 + (1248:ℝ)*m47 + (480:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram035
#print axioms Erdos132.NineIntegralGram035.spectrum
