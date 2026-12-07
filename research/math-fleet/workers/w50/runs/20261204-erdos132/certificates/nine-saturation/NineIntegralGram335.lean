import NineGramPencil

namespace Erdos132.NineIntegralGram335
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 335. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xaedb1846c0e974181c963063288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-13:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-9:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-7:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 1-v 5)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 3-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 4-v 0)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 1-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 0-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 4) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 0-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 4) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 3-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 4-v 0)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 0-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 4) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 3-v 3) (v 2+v 4-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 3-v 3) (v 2+v 1-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 0-v 1) (v 2+v 0-v 4) (v 2+v 3-v 3) (v 2+v 0-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 4-v 5) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 4-v 0) (v 2+v 1-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 4-v 5) (v 1+v 0-v 1) (v 2+v 0-v 4) (v 2+v 4-v 0) (v 2+v 0-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 1+v 0-v 1) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 0-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 1-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 5) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 1-v 4) (v 2+v 1-v 5) (v 2+v 3-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 1-v 5) (v 2+v 4-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 5) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 1-v 3) (v 2+v 1-v 4) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 5) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 2+v 1-v 4) (v 2+v 1-v 5) (v 2+v 0-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 3-v 3) (v 2+v 4-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 1-v 4) (v 2+v 3-v 3) (v 2+v 1-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 3) (v 2+v 0-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 1-v 3) (v 2+v 1-v 4) (v 2+v 4-v 0) (v 2+v 1-v 4)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 5) (v 0+v 3-v 4) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 1-v 5) (v 2+v 3-v 3)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 1+v 4-v 5) (v 2+v 2-v 8) (v 2+v 1-v 5) (v 2+v 4-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 5) (v 0+v 1-v 3) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 1+v 1-v 3) (v 2+v 2-v 8) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 5) (v 0+v 0-v 0) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 5) (v 2+v 0-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m39 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 4) (v 0+v 1-v 3) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 2+v 1-v 4)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 2+v 0-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m49 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 5) (v 1+v 0-v 5) (v 1+v 2-v 5) (v 1+v 1-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 1+v 0-v 5) (v 1+v 2-v 5) (v 1+v 3-v 1)=0 at m50
  simp only [cofactor,zero] at m50
  have m52 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 5) (v 1+v 0-v 5) (v 1+v 2-v 5) (v 1+v 0-v 3)=0 at m52
  simp only [cofactor,zero] at m52
  have c1 : ((-13:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (24:ℝ)*(((-13:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (-586:ℝ)*m0 + (-804:ℝ)*m1 + (-74:ℝ)*m2 + (718:ℝ)*m3 + (718:ℝ)*m4 + (542:ℝ)*m5 + (109:ℝ)*m6 + (-137:ℝ)*m7 + (151:ℝ)*m8 + (-424:ℝ)*m9 + (-116:ℝ)*m10 + (-400:ℝ)*m11 + (356:ℝ)*m12 + (-619:ℝ)*m13 + (176:ℝ)*m14 + (-148:ℝ)*m15 + (-527:ℝ)*m16 + (-40:ℝ)*m17 + (969:ℝ)*m18 + (160:ℝ)*m19 + (-386:ℝ)*m20 + (-153:ℝ)*m21 + (-143:ℝ)*m22 + (-183:ℝ)*m23 + (834:ℝ)*m24 + (436:ℝ)*m25 + (-32:ℝ)*m26 + (-176:ℝ)*m27 + (477:ℝ)*m28 + (-160:ℝ)*m29 + (40:ℝ)*m30 + (-377:ℝ)*m31 + (-120:ℝ)*m32 + (-653:ℝ)*m33 + (216:ℝ)*m34 + (-72:ℝ)*m35 + (-240:ℝ)*m36 + (144:ℝ)*m37 + (420:ℝ)*m39 + (108:ℝ)*m40 + (-72:ℝ)*m49 + (72:ℝ)*m50 + (36:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-9:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (24:ℝ)*(((-9:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-154:ℝ)*m0 + (-132:ℝ)*m1 + (-122:ℝ)*m2 + (94:ℝ)*m3 + (286:ℝ)*m4 + (110:ℝ)*m5 + (37:ℝ)*m6 + (79:ℝ)*m7 + (31:ℝ)*m8 + (-136:ℝ)*m9 + (-212:ℝ)*m10 + (-16:ℝ)*m11 + (164:ℝ)*m12 + (-115:ℝ)*m13 + (80:ℝ)*m14 + (44:ℝ)*m15 + (-167:ℝ)*m16 + (104:ℝ)*m17 + (273:ℝ)*m18 + (64:ℝ)*m19 + (-2:ℝ)*m20 + (15:ℝ)*m21 + (-167:ℝ)*m22 + (33:ℝ)*m23 + (66:ℝ)*m24 + (100:ℝ)*m25 + (64:ℝ)*m26 + (-80:ℝ)*m27 + (21:ℝ)*m28 + (-64:ℝ)*m29 + (-104:ℝ)*m30 + (31:ℝ)*m31 + (72:ℝ)*m32 + (-5:ℝ)*m33 + (-72:ℝ)*m34 + (24:ℝ)*m35 + (-48:ℝ)*m36 + (48:ℝ)*m37 + (84:ℝ)*m39 + (-132:ℝ)*m40 + (24:ℝ)*m49 + (-24:ℝ)*m50 + (-60:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (24:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (-238:ℝ)*m0 + (-300:ℝ)*m1 + (82:ℝ)*m2 + (202:ℝ)*m3 + (346:ℝ)*m4 + (218:ℝ)*m5 + (31:ℝ)*m6 + (13:ℝ)*m7 + (13:ℝ)*m8 + (-184:ℝ)*m9 + (-92:ℝ)*m10 + (-112:ℝ)*m11 + (140:ℝ)*m12 + (-265:ℝ)*m13 + (80:ℝ)*m14 + (-28:ℝ)*m15 + (-53:ℝ)*m16 + (8:ℝ)*m17 + (291:ℝ)*m18 + (64:ℝ)*m19 + (-134:ℝ)*m20 + (-99:ℝ)*m21 + (-53:ℝ)*m22 + (-45:ℝ)*m23 + (246:ℝ)*m24 + (220:ℝ)*m25 + (-32:ℝ)*m26 + (-80:ℝ)*m27 + (111:ℝ)*m28 + (-64:ℝ)*m29 + (-8:ℝ)*m30 + (-131:ℝ)*m31 + (-72:ℝ)*m32 + (-191:ℝ)*m33 + (72:ℝ)*m34 + (-24:ℝ)*m35 + (-48:ℝ)*m36 + (48:ℝ)*m37 + (108:ℝ)*m39 + (36:ℝ)*m40 + (-24:ℝ)*m49 + (24:ℝ)*m50 + (12:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (24:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-130:ℝ)*m0 + (-228:ℝ)*m1 + (142:ℝ)*m2 + (118:ℝ)*m3 + (166:ℝ)*m4 + (86:ℝ)*m5 + (-143:ℝ)*m6 + (163:ℝ)*m7 + (-29:ℝ)*m8 + (-136:ℝ)*m9 + (-68:ℝ)*m10 + (-16:ℝ)*m11 + (116:ℝ)*m12 + (-343:ℝ)*m13 + (80:ℝ)*m14 + (-4:ℝ)*m15 + (229:ℝ)*m16 + (104:ℝ)*m17 + (189:ℝ)*m18 + (64:ℝ)*m19 + (-122:ℝ)*m20 + (3:ℝ)*m21 + (-59:ℝ)*m22 + (-3:ℝ)*m23 + (42:ℝ)*m24 + (52:ℝ)*m25 + (64:ℝ)*m26 + (-80:ℝ)*m27 + (129:ℝ)*m28 + (-64:ℝ)*m29 + (-8:ℝ)*m30 + (-77:ℝ)*m31 + (-24:ℝ)*m32 + (-113:ℝ)*m33 + (-72:ℝ)*m34 + (24:ℝ)*m35 + (96:ℝ)*m36 + (48:ℝ)*m37 + (-60:ℝ)*m39 + (-84:ℝ)*m40 + (24:ℝ)*m49 + (-24:ℝ)*m50 + (-12:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-7:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (24:ℝ)*(((-7:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (-94:ℝ)*m0 + (-156:ℝ)*m1 + (-110:ℝ)*m2 + (202:ℝ)*m3 + (154:ℝ)*m4 + (74:ℝ)*m5 + (-17:ℝ)*m6 + (13:ℝ)*m7 + (13:ℝ)*m8 + (-40:ℝ)*m9 + (4:ℝ)*m10 + (-112:ℝ)*m11 + (140:ℝ)*m12 + (-121:ℝ)*m13 + (80:ℝ)*m14 + (-28:ℝ)*m15 + (-197:ℝ)*m16 + (8:ℝ)*m17 + (291:ℝ)*m18 + (64:ℝ)*m19 + (-38:ℝ)*m20 + (-99:ℝ)*m21 + (-53:ℝ)*m22 + (-45:ℝ)*m23 + (246:ℝ)*m24 + (124:ℝ)*m25 + (16:ℝ)*m26 + (-80:ℝ)*m27 + (159:ℝ)*m28 + (-64:ℝ)*m29 + (-8:ℝ)*m30 + (-83:ℝ)*m31 + (-24:ℝ)*m32 + (-191:ℝ)*m33 + (72:ℝ)*m34 + (-24:ℝ)*m35 + (48:ℝ)*m37 + (108:ℝ)*m39 + (36:ℝ)*m40 + (-24:ℝ)*m49 + (24:ℝ)*m50 + (12:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram335
#print axioms Erdos132.NineIntegralGram335.spectrum
