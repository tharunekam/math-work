import NineGramPencil

namespace Erdos132.NineIntegralGram082
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 82. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x2590490d052845da0aadc0da440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-9:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 6) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 2-v 5)=0 at m1
  simp only [cofactor,zero] at m1
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 3-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 3-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 0-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 2-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 5) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 0-v 4) (v 0+v 2-v 5) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 2-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 3-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 0-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 3-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 3-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 0-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 3-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 0-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 0-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 5) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 2-v 5) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 0-v 0) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 0-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 1+v 3-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 1+v 0-v 2)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 1-v 5) (v 0+v 2-v 5) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 1-v 5) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m35 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 2+v 0-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 3+v 0-v 2) (v 3+v 0-v 1) (v 3+v 3-v 8)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 6 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 3+v 0-v 2) (v 3+v 0-v 1) (v 3+v 3-v 3)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 6 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 0-v 0) (v 3+v 0-v 2) (v 3+v 0-v 1) (v 3+v 0-v 1)=0 at m38
  simp only [cofactor,zero] at m38
  have m42 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 0-v 1)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 3 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 3-v 1)=0 at m46
  simp only [cofactor,zero] at m46
  have m51 := minor real 1 3 8 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 0-v 8)=0 at m51
  simp only [cofactor,zero] at m51
  have c1 : ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (384:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (-394:ℝ)*m0 + (96:ℝ)*m1 + (76:ℝ)*m3 + (-28:ℝ)*m4 + (32:ℝ)*m5 + (-38:ℝ)*m6 + (259:ℝ)*m7 + (75:ℝ)*m8 + (-206:ℝ)*m9 + (-768:ℝ)*m10 + (-197:ℝ)*m11 + (119:ℝ)*m12 + (60:ℝ)*m13 + (128:ℝ)*m14 + (-175:ℝ)*m15 + (65:ℝ)*m16 + (-248:ℝ)*m17 + (245:ℝ)*m18 + (72:ℝ)*m19 + (1032:ℝ)*m20 + (197:ℝ)*m21 + (96:ℝ)*m22 + (-200:ℝ)*m23 + (-215:ℝ)*m24 + (-308:ℝ)*m25 + (269:ℝ)*m26 + (-269:ℝ)*m27 + (336:ℝ)*m28 + (96:ℝ)*m29 + (-128:ℝ)*m30 + (-176:ℝ)*m31 + (-96:ℝ)*m32 + (-80:ℝ)*m33 + (192:ℝ)*m35 + (240:ℝ)*m36 + (-192:ℝ)*m37 + (-384:ℝ)*m38 + (64:ℝ)*m42 + (128:ℝ)*m43 + (-64:ℝ)*m46 + (192:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (384:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (4224:ℝ)*(((-7:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (16446:ℝ)*m0 + (1056:ℝ)*m1 + (8860:ℝ)*m3 + (-13484:ℝ)*m4 + (-16416:ℝ)*m5 + (6738:ℝ)*m6 + (-1145:ℝ)*m7 + (-19217:ℝ)*m8 + (3626:ℝ)*m9 + (22336:ℝ)*m10 + (-545:ℝ)*m11 + (-5077:ℝ)*m12 + (18156:ℝ)*m13 + (4224:ℝ)*m14 + (4605:ℝ)*m15 + (-6483:ℝ)*m16 + (424:ℝ)*m17 + (-5455:ℝ)*m18 + (-5912:ℝ)*m19 + (-32152:ℝ)*m20 + (545:ℝ)*m21 + (1056:ℝ)*m22 + (10840:ℝ)*m23 + (-4523:ℝ)*m24 + (-11812:ℝ)*m25 + (-8887:ℝ)*m26 + (8887:ℝ)*m27 + (-19376:ℝ)*m28 + (1056:ℝ)*m29 + (1408:ℝ)*m30 + (-3344:ℝ)*m31 + (-1056:ℝ)*m32 + (-2288:ℝ)*m33 + (-6336:ℝ)*m35 + (-2640:ℝ)*m36 + (2112:ℝ)*m37 + (4224:ℝ)*m38 + (2112:ℝ)*m42 + (1408:ℝ)*m43 + (2816:ℝ)*m44 + (-16896:ℝ)*m45 + (704:ℝ)*m46 + (-2112:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4224:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (384:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (-642:ℝ)*m0 + (96:ℝ)*m1 + (-868:ℝ)*m3 + (788:ℝ)*m4 + (96:ℝ)*m5 + (-462:ℝ)*m6 + (695:ℝ)*m7 + (479:ℝ)*m8 + (-470:ℝ)*m9 + (-2368:ℝ)*m10 + (-433:ℝ)*m11 + (283:ℝ)*m12 + (12:ℝ)*m13 + (384:ℝ)*m14 + (-627:ℝ)*m15 + (573:ℝ)*m16 + (-472:ℝ)*m17 + (865:ℝ)*m18 + (-472:ℝ)*m19 + (5224:ℝ)*m20 + (433:ℝ)*m21 + (96:ℝ)*m22 + (-232:ℝ)*m23 + (-379:ℝ)*m24 + (-1124:ℝ)*m25 + (793:ℝ)*m26 + (-793:ℝ)*m27 + (4880:ℝ)*m28 + (96:ℝ)*m29 + (128:ℝ)*m30 + (-304:ℝ)*m31 + (-96:ℝ)*m32 + (-208:ℝ)*m33 + (96:ℝ)*m35 + (432:ℝ)*m36 + (-576:ℝ)*m37 + (192:ℝ)*m42 + (128:ℝ)*m43 + (256:ℝ)*m44 + (64:ℝ)*m46 + (-192:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (384:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (96:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (158:ℝ)*m0 + (140:ℝ)*m3 + (-180:ℝ)*m4 + (-160:ℝ)*m5 + (58:ℝ)*m6 + (-37:ℝ)*m7 + (-197:ℝ)*m8 + (66:ℝ)*m9 + (256:ℝ)*m10 + (11:ℝ)*m11 + (-89:ℝ)*m12 + (180:ℝ)*m13 + (32:ℝ)*m14 + (65:ℝ)*m15 + (-79:ℝ)*m16 + (8:ℝ)*m17 + (-83:ℝ)*m18 + (-56:ℝ)*m19 + (-472:ℝ)*m20 + (-11:ℝ)*m21 + (128:ℝ)*m23 + (-31:ℝ)*m24 + (-84:ℝ)*m25 + (-107:ℝ)*m26 + (107:ℝ)*m27 + (-368:ℝ)*m28 + (32:ℝ)*m30 + (-16:ℝ)*m31 + (-16:ℝ)*m33 + (-48:ℝ)*m35 + (16:ℝ)*m42 + (32:ℝ)*m44 + (-192:ℝ)*m45 + (16:ℝ)*m46 + (-48:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-9:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (4224:ℝ)*(((-9:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (17222:ℝ)*m0 + (1056:ℝ)*m1 + (19692:ℝ)*m3 + (-20732:ℝ)*m4 + (-19168:ℝ)*m5 + (9898:ℝ)*m6 + (-2757:ℝ)*m7 + (-17149:ℝ)*m8 + (4130:ℝ)*m9 + (20480:ℝ)*m10 + (-141:ℝ)*m11 + (-14001:ℝ)*m12 + (23868:ℝ)*m13 + (7040:ℝ)*m14 + (10169:ℝ)*m15 + (-11479:ℝ)*m16 + (-1080:ℝ)*m17 + (-2787:ℝ)*m18 + (1736:ℝ)*m19 + (-28472:ℝ)*m20 + (141:ℝ)*m21 + (1056:ℝ)*m22 + (13752:ℝ)*m23 + (-6735:ℝ)*m24 + (-9556:ℝ)*m25 + (-9387:ℝ)*m26 + (9387:ℝ)*m27 + (-12784:ℝ)*m28 + (1056:ℝ)*m29 + (4224:ℝ)*m30 + (-4752:ℝ)*m31 + (-1056:ℝ)*m32 + (-3696:ℝ)*m33 + (-5280:ℝ)*m35 + (-4752:ℝ)*m36 + (6336:ℝ)*m37 + (3520:ℝ)*m42 + (1408:ℝ)*m43 + (5632:ℝ)*m44 + (-16896:ℝ)*m45 + (2112:ℝ)*m46 + (-6336:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4224:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram082
#print axioms Erdos132.NineIntegralGram082.spectrum
