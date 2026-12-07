import NineGramPencil

namespace Erdos132.NineIntegralGram596
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 596. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x928924623805b5c81c89911c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (-1:ℝ)*v 1 + (3:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (3:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (6:ℝ)*v 4) = 0 ∧
    ((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (3:ℝ)*v 5) = 0 ∧
    ((13:ℝ)*v 0^2 + (-22:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 4-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 3-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 4-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 0-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 3-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 0-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 3-v 5) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 0-v 5) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 0-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 4-v 3) (v 1+v 3-v 5) (v 2+v 0-v 3) (v 2+v 4-v 0) (v 2+v 3-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 4-v 3) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 4-v 0) (v 2+v 4-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 4-v 3) (v 1+v 0-v 5) (v 2+v 0-v 3) (v 2+v 4-v 0) (v 2+v 0-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 3-v 5) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 3-v 4) (v 2+v 4-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 0-v 3) (v 2+v 3-v 4) (v 2+v 0-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m24 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 1) (v 0+v 4-v 4) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 1+v 3-v 5) (v 2+v 1-v 4) (v 2+v 4-v 0) (v 2+v 3-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m27 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 1+v 3-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 1+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 4-v 4) (v 0+v 3-v 4) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 1+v 3-v 5) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 2+v 3-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 2-v 4) (v 1+v 3-v 5) (v 1+v 4-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4) (v 2+v 4-v 3)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4) (v 2+v 0-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 5 6 7
  change cofactor (v 0+v 4-v 4) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 4-v 3) (v 1+v 3-v 5) (v 1+v 4-v 5) (v 2+v 4-v 0) (v 2+v 3-v 4) (v 2+v 4-v 3)=0 at m33
  unfold cofactor at m33
  have m34 := minor real 1 2 3 5 6 8
  change cofactor (v 0+v 4-v 4) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 4-v 3) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 4-v 0) (v 2+v 3-v 4) (v 2+v 0-v 4)=0 at m34
  unfold cofactor at m34
  have m35 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 4+v 0-v 4) (v 4+v 1-v 3) (v 4+v 4-v 8)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 4+v 0-v 4) (v 4+v 1-v 3) (v 4+v 3-v 4)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 4+v 0-v 4) (v 4+v 2-v 0) (v 4+v 4-v 8)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 5 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 4-v 3) (v 1+v 3-v 5) (v 4+v 0-v 4) (v 4+v 4-v 8) (v 4+v 3-v 4)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 4) (v 3+v 1-v 5) (v 3+v 3-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have m42 := minor real 1 2 8 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 0+v 0-v 0) (v 0+v 1-v 5) (v 0+v 0-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 3 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 4+v 0-v 4) (v 4+v 2-v 0) (v 4+v 4-v 8)=0 at m43
  simp only [cofactor,zero] at m43
  have c2 : ((-4:ℝ)*v 0 + (-1:ℝ)*v 1 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (72:ℝ)*(((-4:ℝ)*v 0 + (-1:ℝ)*v 1 + (3:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-194:ℝ)*m0 + (-394:ℝ)*m1 + (600:ℝ)*m2 + (183:ℝ)*m3 + (-255:ℝ)*m4 + (126:ℝ)*m5 + (184:ℝ)*m6 + (-416:ℝ)*m7 + (-514:ℝ)*m8 + (586:ℝ)*m9 + (30:ℝ)*m10 + (-444:ℝ)*m11 + (384:ℝ)*m12 + (-102:ℝ)*m13 + (-401:ℝ)*m14 + (-151:ℝ)*m15 + (-198:ℝ)*m16 + (-360:ℝ)*m17 + (504:ℝ)*m18 + (-184:ℝ)*m19 + (368:ℝ)*m20 + (-90:ℝ)*m21 + (90:ℝ)*m22 + (180:ℝ)*m24 + (36:ℝ)*m27 + (36:ℝ)*m28 + (-72:ℝ)*m29 + (-72:ℝ)*m30 + (-144:ℝ)*m31 + (288:ℝ)*m32 + (144:ℝ)*m33 + (-288:ℝ)*m34 + (-102:ℝ)*m35 + (36:ℝ)*m36 + (322:ℝ)*m37 + (-12:ℝ)*m38 + (36:ℝ)*m39 + (-36:ℝ)*m42 + (24:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (72:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (3:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-50:ℝ)*m0 + (-214:ℝ)*m1 + (168:ℝ)*m2 + (183:ℝ)*m3 + (-255:ℝ)*m4 + (126:ℝ)*m5 + (112:ℝ)*m6 + (-164:ℝ)*m7 + (-442:ℝ)*m8 + (514:ℝ)*m9 + (30:ℝ)*m10 + (-336:ℝ)*m11 + (384:ℝ)*m12 + (-102:ℝ)*m13 + (-473:ℝ)*m14 + (-79:ℝ)*m15 + (-198:ℝ)*m16 + (-360:ℝ)*m17 + (504:ℝ)*m18 + (-112:ℝ)*m19 + (224:ℝ)*m20 + (-90:ℝ)*m21 + (90:ℝ)*m22 + (180:ℝ)*m24 + (36:ℝ)*m27 + (36:ℝ)*m28 + (-72:ℝ)*m29 + (-72:ℝ)*m30 + (-144:ℝ)*m31 + (288:ℝ)*m32 + (144:ℝ)*m33 + (-288:ℝ)*m34 + (6:ℝ)*m35 + (36:ℝ)*m36 + (34:ℝ)*m37 + (-12:ℝ)*m38 + (36:ℝ)*m39 + (-36:ℝ)*m42 + (24:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (6:ℝ)*v 4) = 0 := by
    have vanishes : (36:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (6:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-190:ℝ)*m0 + (-500:ℝ)*m1 + (732:ℝ)*m2 + (357:ℝ)*m3 + (-285:ℝ)*m4 + (-126:ℝ)*m5 + (224:ℝ)*m6 + (-130:ℝ)*m7 + (-362:ℝ)*m8 + (362:ℝ)*m9 + (-102:ℝ)*m10 + (102:ℝ)*m11 + (-456:ℝ)*m12 + (174:ℝ)*m13 + (269:ℝ)*m14 + (283:ℝ)*m15 + (198:ℝ)*m16 + (360:ℝ)*m17 + (-504:ℝ)*m18 + (-224:ℝ)*m19 + (448:ℝ)*m20 + (90:ℝ)*m21 + (-90:ℝ)*m22 + (-180:ℝ)*m24 + (-36:ℝ)*m27 + (-36:ℝ)*m28 + (72:ℝ)*m29 + (72:ℝ)*m30 + (144:ℝ)*m31 + (-288:ℝ)*m32 + (-144:ℝ)*m33 + (288:ℝ)*m34 + (48:ℝ)*m35 + (-36:ℝ)*m36 + (158:ℝ)*m37 + (12:ℝ)*m38 + (-36:ℝ)*m39 + (36:ℝ)*m42 + (48:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (72:ℝ)*(((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (3:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-154:ℝ)*m0 + (-482:ℝ)*m1 + (660:ℝ)*m2 + (393:ℝ)*m3 + (-321:ℝ)*m4 + (-126:ℝ)*m5 + (224:ℝ)*m6 + (-112:ℝ)*m7 + (-398:ℝ)*m8 + (434:ℝ)*m9 + (-102:ℝ)*m10 + (84:ℝ)*m11 + (-420:ℝ)*m12 + (174:ℝ)*m13 + (161:ℝ)*m14 + (247:ℝ)*m15 + (198:ℝ)*m16 + (360:ℝ)*m17 + (-504:ℝ)*m18 + (-224:ℝ)*m19 + (448:ℝ)*m20 + (90:ℝ)*m21 + (-90:ℝ)*m22 + (-180:ℝ)*m24 + (-36:ℝ)*m27 + (-36:ℝ)*m28 + (72:ℝ)*m29 + (72:ℝ)*m30 + (144:ℝ)*m31 + (-288:ℝ)*m32 + (-144:ℝ)*m33 + (288:ℝ)*m34 + (66:ℝ)*m35 + (-36:ℝ)*m36 + (122:ℝ)*m37 + (84:ℝ)*m38 + (-36:ℝ)*m39 + (36:ℝ)*m42 + (48:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c1 : ((13:ℝ)*v 0^2 + (-22:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
    have vanishes : (18:ℝ)*(((13:ℝ)*v 0^2 + (-22:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2)*v 0) = 0 := by
      linear_combination (-107:ℝ)*m0 + (-310:ℝ)*m1 + (366:ℝ)*m2 + (246:ℝ)*m3 + (-282:ℝ)*m4 + (90:ℝ)*m5 + (190:ℝ)*m6 + (-158:ℝ)*m7 + (-448:ℝ)*m8 + (457:ℝ)*m9 + (-15:ℝ)*m10 + (-174:ℝ)*m11 + (195:ℝ)*m12 + (-21:ℝ)*m13 + (-314:ℝ)*m14 + (14:ℝ)*m15 + (-18:ℝ)*m16 + (-144:ℝ)*m17 + (72:ℝ)*m18 + (-136:ℝ)*m19 + (272:ℝ)*m20 + (-90:ℝ)*m21 + (90:ℝ)*m22 + (180:ℝ)*m24 + (-18:ℝ)*m27 + (36:ℝ)*m28 + (-72:ℝ)*m29 + (-72:ℝ)*m30 + (-144:ℝ)*m31 + (288:ℝ)*m32 + (144:ℝ)*m33 + (-288:ℝ)*m34 + (-48:ℝ)*m35 + (36:ℝ)*m36 + (76:ℝ)*m37 + (-12:ℝ)*m38 + (36:ℝ)*m39 + (-36:ℝ)*m42 + (33:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (18:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram596
#print axioms Erdos132.NineIntegralGram596.spectrum
