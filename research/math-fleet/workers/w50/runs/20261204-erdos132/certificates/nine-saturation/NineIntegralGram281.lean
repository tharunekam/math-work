import NineGramPencil

namespace Erdos132.NineIntegralGram281
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 281. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4aa45156950d44ca54a2290b088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 0-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 3-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 1-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 4-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 4-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 0-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 3-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 1-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 4-v 2) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 4-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 4-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 3-v 1) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 1-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 1) (v 1+v 4-v 2) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 4-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 3-v 1) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 4-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 2+v 0-v 4) (v 2+v 1-v 2) (v 2+v 4-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 1-v 2) (v 2+v 4-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m23 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 2+v 1-v 5) (v 2+v 0-v 1) (v 2+v 3-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 0-v 1) (v 2+v 1-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 5) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 1-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m28 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 5) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 4-v 5) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 4-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 4) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 2-v 5) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 2+v 2-v 8) (v 2+v 0-v 1) (v 2+v 3-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 0-v 8)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 3-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 1-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 1) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 3-v 5)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m39 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have m43 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 4) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 3-v 5)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 3 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 5)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 3 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 1-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 2)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 3 4 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 3-v 5)=0 at m46
  simp only [cofactor,zero] at m46
  have c1 : ((-4:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (96:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (581:ℝ)*m0 + (-185:ℝ)*m1 + (72:ℝ)*m2 + (-760:ℝ)*m3 + (456:ℝ)*m4 + (-293:ℝ)*m5 + (-93:ℝ)*m6 + (72:ℝ)*m7 + (464:ℝ)*m8 + (340:ℝ)*m9 + (93:ℝ)*m10 + (-40:ℝ)*m11 + (92:ℝ)*m12 + (-340:ℝ)*m13 + (234:ℝ)*m14 + (96:ℝ)*m15 + (80:ℝ)*m16 + (88:ℝ)*m17 + (-464:ℝ)*m18 + (-196:ℝ)*m19 + (48:ℝ)*m20 + (-492:ℝ)*m21 + (-246:ℝ)*m23 + (-80:ℝ)*m24 + (-96:ℝ)*m25 + (96:ℝ)*m26 + (48:ℝ)*m28 + (16:ℝ)*m29 + (-160:ℝ)*m30 + (-128:ℝ)*m31 + (384:ℝ)*m32 + (48:ℝ)*m33 + (144:ℝ)*m39 + (80:ℝ)*m43 + (-160:ℝ)*m45 + (48:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (96:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-1:ℝ)*m0 + (1:ℝ)*m1 + (-244:ℝ)*m3 + (24:ℝ)*m4 + (-35:ℝ)*m5 + (-75:ℝ)*m6 + (-36:ℝ)*m7 + (-100:ℝ)*m8 + (4:ℝ)*m9 + (-69:ℝ)*m10 + (-28:ℝ)*m11 + (32:ℝ)*m12 + (-4:ℝ)*m13 + (-18:ℝ)*m14 + (24:ℝ)*m15 + (-16:ℝ)*m16 + (4:ℝ)*m17 + (64:ℝ)*m18 + (-112:ℝ)*m19 + (12:ℝ)*m20 + (12:ℝ)*m21 + (6:ℝ)*m23 + (-20:ℝ)*m24 + (-96:ℝ)*m25 + (24:ℝ)*m26 + (12:ℝ)*m28 + (-32:ℝ)*m29 + (32:ℝ)*m30 + (-32:ℝ)*m31 + (96:ℝ)*m32 + (48:ℝ)*m33 + (144:ℝ)*m39 + (-16:ℝ)*m43 + (32:ℝ)*m45 + (48:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (48:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (481:ℝ)*m0 + (-76:ℝ)*m1 + (-30:ℝ)*m2 + (-257:ℝ)*m3 + (432:ℝ)*m4 + (-232:ℝ)*m5 + (72:ℝ)*m6 + (3:ℝ)*m7 + (601:ℝ)*m8 + (314:ℝ)*m9 + (84:ℝ)*m10 + (109:ℝ)*m11 + (85:ℝ)*m12 + (-314:ℝ)*m13 + (294:ℝ)*m14 + (-78:ℝ)*m15 + (88:ℝ)*m16 + (-19:ℝ)*m17 + (-460:ℝ)*m18 + (97:ℝ)*m19 + (33:ℝ)*m20 + (-480:ℝ)*m21 + (-240:ℝ)*m23 + (-79:ℝ)*m24 + (66:ℝ)*m26 + (33:ℝ)*m28 + (44:ℝ)*m29 + (-56:ℝ)*m30 + (32:ℝ)*m31 + (48:ℝ)*m32 + (-24:ℝ)*m34 + (40:ℝ)*m43 + (-48:ℝ)*m44 + (16:ℝ)*m45 + (24:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-7:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (48:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (37:ℝ)*m0 + (62:ℝ)*m1 + (18:ℝ)*m2 + (73:ℝ)*m3 + (120:ℝ)*m4 + (26:ℝ)*m5 + (-42:ℝ)*m6 + (9:ℝ)*m7 + (199:ℝ)*m8 + (86:ℝ)*m9 + (6:ℝ)*m10 + (-17:ℝ)*m11 + (-77:ℝ)*m12 + (-86:ℝ)*m13 + (54:ℝ)*m14 + (30:ℝ)*m15 + (16:ℝ)*m16 + (23:ℝ)*m17 + (-100:ℝ)*m18 + (31:ℝ)*m19 + (15:ℝ)*m20 + (-120:ℝ)*m21 + (-60:ℝ)*m23 + (-25:ℝ)*m24 + (-48:ℝ)*m25 + (30:ℝ)*m26 + (15:ℝ)*m28 + (-4:ℝ)*m29 + (-32:ℝ)*m30 + (-40:ℝ)*m31 + (-96:ℝ)*m32 + (24:ℝ)*m33 + (72:ℝ)*m39 + (16:ℝ)*m43 + (-32:ℝ)*m45 + (24:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (48:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (40:ℝ)*m0 + (23:ℝ)*m1 + (18:ℝ)*m2 + (-47:ℝ)*m3 + (48:ℝ)*m4 + (-25:ℝ)*m5 + (-45:ℝ)*m6 + (9:ℝ)*m7 + (7:ℝ)*m8 + (50:ℝ)*m9 + (-15:ℝ)*m10 + (-17:ℝ)*m11 + (7:ℝ)*m12 + (-50:ℝ)*m13 + (36:ℝ)*m14 + (30:ℝ)*m15 + (16:ℝ)*m16 + (23:ℝ)*m17 + (-100:ℝ)*m18 + (19:ℝ)*m19 + (15:ℝ)*m20 + (-12:ℝ)*m21 + (-6:ℝ)*m23 + (-25:ℝ)*m24 + (30:ℝ)*m26 + (15:ℝ)*m28 + (-4:ℝ)*m29 + (-32:ℝ)*m30 + (-40:ℝ)*m31 + (48:ℝ)*m32 + (24:ℝ)*m33 + (16:ℝ)*m43 + (-32:ℝ)*m45 + (24:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram281
#print axioms Erdos132.NineIntegralGram281.spectrum
