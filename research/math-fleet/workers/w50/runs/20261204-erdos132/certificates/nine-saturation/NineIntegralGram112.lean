import NineGramPencil

namespace Erdos132.NineIntegralGram112
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 112. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb55428492702883098501423440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-2:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (2:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (2:ℝ)*v 3 + (2:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 5) = 0 ∧
    ((1:ℝ)*v 0^2 + (-12:ℝ)*v 0*v 3 + (8:ℝ)*v 3^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 1-v 0) (v 1+v 0-v 0) (v 1+v 0-v 0) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 0-v 0) (v 1+v 2-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 0) (v 1+v 0-v 0) (v 1+v 0-v 0) (v 1+v 3-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 4-v 0) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 0-v 0) (v 1+v 4-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 3-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 0) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 4-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 0) (v 0+v 0-v 1) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 3-v 4) (v 1+v 4-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 4-v 0) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 1+v 2-v 0) (v 1+v 3-v 4) (v 1+v 4-v 3)=0 at m7
  unfold cofactor at m7
  have m8 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 0) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 3-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 4-v 0) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 4-v 2) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 4-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 0-v 3) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 0-v 4) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 0-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 2) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 3-v 0) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 3-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 3) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 0-v 4) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 0-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 2-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 0) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 2)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 3) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 0-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m21 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 0) (v 0+v 0-v 1) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 4-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 3) (v 0+v 0-v 1) (v 0+v 3-v 0) (v 0+v 0-v 4) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 0-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 3-v 0) (v 0+v 2-v 2) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 2-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m25 := minor real 1 2 4 2 4 5
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 2 4 6
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 4-v 0) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 2 4 7
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 2 4 8
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 2-v 2) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 2 5 6
  change cofactor (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 4-v 0) (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 4-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 2 5 7
  change cofactor (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 0-v 4) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 0-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 2 5 8
  change cofactor (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 2-v 2) (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 2-v 2) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 2-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 3 4 5
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 2+v 1-v 0) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 4 5 7
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 0-v 3) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 0+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 2) (v 2+v 0-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 4 5 8
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 0+v 2-v 2) (v 2+v 2-v 8) (v 2+v 3-v 2) (v 2+v 2-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m37 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 2) (v 3+v 0-v 2) (v 3+v 2-v 2) (v 3+v 3-v 8)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 4 5 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 2) (v 3+v 0-v 2) (v 3+v 2-v 2) (v 3+v 4-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 4 5 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 0) (v 3+v 0-v 2) (v 3+v 2-v 2) (v 3+v 0-v 2)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 4 5 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 2-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 5) (v 3+v 0-v 2) (v 3+v 2-v 2) (v 3+v 2-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 4 5 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 3) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 0-v 0) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 0-v 2)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 4 5 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 2) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 2-v 5) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 2-v 5)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 4 5 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 0) (v 0+v 0-v 3) (v 2+v 0-v 4) (v 2+v 4-v 2) (v 2+v 0-v 0) (v 3+v 0-v 2) (v 3+v 4-v 0) (v 3+v 0-v 2)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 4 5 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 0) (v 0+v 2-v 2) (v 2+v 0-v 4) (v 2+v 4-v 2) (v 2+v 2-v 5) (v 3+v 0-v 2) (v 3+v 4-v 0) (v 3+v 2-v 5)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 4 5 2 4 6
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 4-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 2) (v 3+v 0-v 0) (v 3+v 2-v 2) (v 3+v 4-v 0)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 4 5 2 5 8
  change cofactor (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 2-v 2) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 2-v 5) (v 3+v 0-v 0) (v 3+v 3-v 8) (v 3+v 2-v 5)=0 at m46
  simp only [cofactor,zero] at m46
  have c1 : ((-2:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (4:ℝ)*(((-2:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-1:ℝ)*m2 + (1:ℝ)*m3 + (1:ℝ)*m4 + (-2:ℝ)*m5 + (-2:ℝ)*m6 + (-2:ℝ)*m8 + (3:ℝ)*m11 + (-1:ℝ)*m13 + (-1:ℝ)*m14 + (-1:ℝ)*m15 + (-1:ℝ)*m17 + (-4:ℝ)*m19 + (-3:ℝ)*m21 + (1:ℝ)*m26 + (4:ℝ)*m27 + (4:ℝ)*m29 + (-7:ℝ)*m32 + (-4:ℝ)*m37 + (4:ℝ)*m38 + (-4:ℝ)*m41 + (4:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (2:ℝ)*v 2) = 0 := by
    have vanishes : (16:ℝ)*(((-1:ℝ)*v 0 + (2:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-9:ℝ)*m0 + (13:ℝ)*m1 + (13:ℝ)*m2 + (10:ℝ)*m3 + (-5:ℝ)*m4 + (3:ℝ)*m5 + (3:ℝ)*m6 + (12:ℝ)*m8 + (-2:ℝ)*m10 + (-16:ℝ)*m11 + (6:ℝ)*m13 + (20:ℝ)*m14 + (8:ℝ)*m15 + (2:ℝ)*m17 + (8:ℝ)*m18 + (16:ℝ)*m19 + (14:ℝ)*m21 + (-8:ℝ)*m22 + (6:ℝ)*m26 + (-16:ℝ)*m27 + (-16:ℝ)*m29 + (-8:ℝ)*m30 + (30:ℝ)*m32 + (8:ℝ)*m37 + (-8:ℝ)*m38 + (8:ℝ)*m41 + (-8:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (2:ℝ)*v 3 + (2:ℝ)*v 4) = 0 := by
    have vanishes : (16:ℝ)*(((-3:ℝ)*v 0 + (2:ℝ)*v 3 + (2:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-53:ℝ)*m0 + (21:ℝ)*m1 + (49:ℝ)*m2 + (142:ℝ)*m3 + (-89:ℝ)*m4 + (-93:ℝ)*m5 + (-93:ℝ)*m6 + (32:ℝ)*m7 + (-24:ℝ)*m8 + (12:ℝ)*m9 + (46:ℝ)*m10 + (24:ℝ)*m11 + (34:ℝ)*m13 + (-8:ℝ)*m14 + (26:ℝ)*m17 + (24:ℝ)*m18 + (-32:ℝ)*m19 + (-10:ℝ)*m21 + (8:ℝ)*m22 + (-32:ℝ)*m25 + (-18:ℝ)*m26 + (32:ℝ)*m27 + (-16:ℝ)*m29 + (8:ℝ)*m30 + (-10:ℝ)*m32 + (-8:ℝ)*m37 + (24:ℝ)*m38 + (16:ℝ)*m39 + (-24:ℝ)*m41 + (24:ℝ)*m43 + (-16:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (16:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (17:ℝ)*m0 + (91:ℝ)*m1 + (-5:ℝ)*m2 + (-154:ℝ)*m3 + (133:ℝ)*m4 + (149:ℝ)*m5 + (133:ℝ)*m6 + (-112:ℝ)*m7 + (68:ℝ)*m8 + (-32:ℝ)*m9 + (-70:ℝ)*m10 + (-104:ℝ)*m11 + (16:ℝ)*m12 + (-54:ℝ)*m13 + (220:ℝ)*m14 + (16:ℝ)*m15 + (16:ℝ)*m16 + (-74:ℝ)*m17 + (-40:ℝ)*m18 + (96:ℝ)*m19 + (2:ℝ)*m21 + (48:ℝ)*m22 + (-32:ℝ)*m23 + (24:ℝ)*m25 + (-38:ℝ)*m26 + (-104:ℝ)*m27 + (32:ℝ)*m28 + (-8:ℝ)*m29 + (-24:ℝ)*m30 + (32:ℝ)*m31 + (250:ℝ)*m32 + (-64:ℝ)*m33 + (-32:ℝ)*m34 + (32:ℝ)*m37 + (-24:ℝ)*m38 + (8:ℝ)*m39 + (-32:ℝ)*m40 + (24:ℝ)*m41 + (-32:ℝ)*m42 + (-24:ℝ)*m43 + (-32:ℝ)*m44 + (-8:ℝ)*m45 + (32:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((1:ℝ)*v 0^2 + (-12:ℝ)*v 0*v 3 + (8:ℝ)*v 3^2) = 0 := by
    have vanishes : (16:ℝ)*(((1:ℝ)*v 0^2 + (-12:ℝ)*v 0*v 3 + (8:ℝ)*v 3^2)*v 0) = 0 := by
      linear_combination (-343:ℝ)*m0 + (-235:ℝ)*m1 + (331:ℝ)*m2 + (1276:ℝ)*m3 + (-1067:ℝ)*m4 + (-929:ℝ)*m5 + (-897:ℝ)*m6 + (672:ℝ)*m7 + (-346:ℝ)*m8 + (226:ℝ)*m9 + (270:ℝ)*m10 + (376:ℝ)*m11 + (180:ℝ)*m13 + (-650:ℝ)*m14 + (8:ℝ)*m15 + (338:ℝ)*m17 + (288:ℝ)*m18 + (-440:ℝ)*m19 + (166:ℝ)*m21 + (-224:ℝ)*m22 + (-128:ℝ)*m25 + (174:ℝ)*m26 + (392:ℝ)*m27 + (-264:ℝ)*m29 + (48:ℝ)*m30 + (-658:ℝ)*m32 + (256:ℝ)*m33 + (-40:ℝ)*m37 + (56:ℝ)*m38 + (80:ℝ)*m39 + (-56:ℝ)*m41 + (-8:ℝ)*m43 + (-80:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c1,c2,c4,c5,c3⟩

end Erdos132.NineIntegralGram112
#print axioms Erdos132.NineIntegralGram112.spectrum
