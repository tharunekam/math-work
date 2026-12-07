import NineGramPencil

namespace Erdos132.NineIntegralGram632
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 632. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4d96d821a2ca6882c70a12c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (-3:ℝ)*v 1 + (4:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (4:ℝ)*v 5) = 0 ∧
    ((1:ℝ)*v 0^2 + (-14:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz4 : v 4 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 5)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 4-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 1) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 5-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 0-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 3-v 5) (v 2+v 4-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 5-v 1) (v 2+v 0-v 1) (v 2+v 3-v 5) (v 2+v 5-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 3-v 5) (v 2+v 4-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 2+v 0-v 1) (v 2+v 3-v 5) (v 2+v 0-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 4) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 5-v 1) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 5-v 5) (v 2+v 4-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 4) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 5-v 1) (v 1+v 0-v 4) (v 2+v 0-v 1) (v 2+v 5-v 5) (v 2+v 0-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 5-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 5-v 5)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 3-v 5) (v 2+v 4-v 0)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 5-v 1) (v 2+v 1-v 4) (v 2+v 3-v 5) (v 2+v 5-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 3-v 5) (v 2+v 4-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 3) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 5-v 1) (v 2+v 1-v 4) (v 2+v 4-v 0) (v 2+v 5-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 5-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 5-v 1) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 5-v 5) (v 2+v 4-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m20 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 3-v 8)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 4-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 1) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 5-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 4-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 0-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 3+v 0-v 4) (v 3+v 2-v 5) (v 3+v 3-v 8)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 2-v 5) (v 3+v 4-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 5-v 4) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 5-v 1) (v 3+v 0-v 4) (v 3+v 2-v 5) (v 3+v 5-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 4-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 5-v 1) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 5-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 4-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 0-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 5-v 4) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 5-v 1) (v 3+v 0-v 4) (v 3+v 4-v 0) (v 3+v 5-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 4-v 0) (v 3+v 4-v 5)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 0-v 4) (v 3+v 0-v 4) (v 3+v 4-v 0) (v 3+v 0-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 4) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 5-v 1) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 5-v 4) (v 3+v 4-v 5)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 4) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 5-v 1) (v 1+v 0-v 4) (v 3+v 0-v 4) (v 3+v 5-v 4) (v 3+v 0-v 5)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 0-v 4) (v 3+v 0-v 4) (v 3+v 4-v 5) (v 3+v 0-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 3+v 1-v 0) (v 3+v 2-v 5) (v 3+v 3-v 8)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 3+v 1-v 0) (v 3+v 2-v 5) (v 3+v 4-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 5-v 1) (v 3+v 1-v 0) (v 3+v 2-v 5) (v 3+v 5-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 3+v 1-v 0) (v 3+v 2-v 5) (v 3+v 4-v 5)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 0-v 4) (v 3+v 1-v 0) (v 3+v 2-v 5) (v 3+v 0-v 5)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 5-v 1) (v 3+v 1-v 0) (v 3+v 3-v 8) (v 3+v 5-v 4)=0 at m43
  simp only [cofactor,zero] at m43
  have m45 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 4-v 0) (v 4+v 0-v 3) (v 4+v 3-v 0) (v 4+v 4-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 4 5 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 5-v 4) (v 4+v 0-v 3) (v 4+v 3-v 0) (v 4+v 5-v 5)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 4 5 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 4) (v 0+v 0-v 0) (v 3+v 0-v 4) (v 3+v 5-v 4) (v 3+v 0-v 5) (v 4+v 0-v 3) (v 4+v 5-v 5) (v 4+v 0-v 5)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 4 6 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 5-v 4) (v 5+v 0-v 4) (v 5+v 3-v 4) (v 5+v 5-v 8)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 2 3 4 2 3 4
  change cofactor (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 3+v 1-v 0) (v 3+v 2-v 5) (v 3+v 3-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 2 3 4 2 3 5
  change cofactor (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 3+v 1-v 0) (v 3+v 2-v 5) (v 3+v 4-v 0)=0 at m50
  simp only [cofactor,zero] at m50
  have m51 := minor real 2 3 4 2 3 6
  change cofactor (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 5-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 5-v 5) (v 3+v 1-v 0) (v 3+v 2-v 5) (v 3+v 5-v 4)=0 at m51
  simp only [cofactor,zero] at m51
  have c2 : ((-3:ℝ)*v 0 + (-3:ℝ)*v 1 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (4320:ℝ)*(((-3:ℝ)*v 0 + (-3:ℝ)*v 1 + (4:ℝ)*v 2)*v 0*v 4) = 0 := by
      linear_combination (-4332:ℝ)*m0 + (7424:ℝ)*m1 + (-4628:ℝ)*m2 + (9750:ℝ)*m3 + (1314:ℝ)*m4 + (7992:ℝ)*m5 + (16505:ℝ)*m6 + (-19900:ℝ)*m7 + (9940:ℝ)*m8 + (588:ℝ)*m9 + (-24660:ℝ)*m10 + (15744:ℝ)*m11 + (-2796:ℝ)*m12 + (-1728:ℝ)*m13 + (-9020:ℝ)*m14 + (17976:ℝ)*m15 + (9336:ℝ)*m16 + (8640:ℝ)*m17 + (10368:ℝ)*m18 + (-12475:ℝ)*m20 + (-8775:ℝ)*m21 + (12120:ℝ)*m22 + (26940:ℝ)*m23 + (-5580:ℝ)*m24 + (-2725:ℝ)*m25 + (5475:ℝ)*m26 + (17740:ℝ)*m27 + (-8640:ℝ)*m28 + (-36200:ℝ)*m29 + (-3220:ℝ)*m30 + (5340:ℝ)*m31 + (-17280:ℝ)*m32 + (8640:ℝ)*m34 + (-28260:ℝ)*m35 + (-18060:ℝ)*m36 + (3060:ℝ)*m37 + (-2480:ℝ)*m38 + (1860:ℝ)*m40 + (1860:ℝ)*m41 + (620:ℝ)*m42 + (-8640:ℝ)*m46 + (8640:ℝ)*m47 + (-4320:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4320:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 3) = 0 := by
    have vanishes : (4320:ℝ)*(((-3:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 3)*v 0*v 4) = 0 := by
      linear_combination (-7572:ℝ)*m0 + (17792:ℝ)*m1 + (-524:ℝ)*m2 + (-2886:ℝ)*m3 + (8334:ℝ)*m4 + (7560:ℝ)*m5 + (9935:ℝ)*m6 + (-5860:ℝ)*m7 + (11020:ℝ)*m8 + (11604:ℝ)*m9 + (-30060:ℝ)*m10 + (-6720:ℝ)*m11 + (12:ℝ)*m12 + (-3620:ℝ)*m14 + (5448:ℝ)*m15 + (5448:ℝ)*m16 + (-11485:ℝ)*m20 + (-8145:ℝ)*m21 + (9960:ℝ)*m22 + (21540:ℝ)*m23 + (-4500:ℝ)*m24 + (-2275:ℝ)*m25 + (2325:ℝ)*m26 + (16660:ℝ)*m27 + (-8640:ℝ)*m28 + (-28280:ℝ)*m29 + (2900:ℝ)*m30 + (2820:ℝ)*m31 + (-12960:ℝ)*m32 + (-4320:ℝ)*m33 + (8640:ℝ)*m34 + (-22140:ℝ)*m35 + (-11220:ℝ)*m36 + (-7380:ℝ)*m37 + (1840:ℝ)*m38 + (-1380:ℝ)*m40 + (-1380:ℝ)*m41 + (-460:ℝ)*m42 + (-540:ℝ)*m45 + (-6480:ℝ)*m46 + (4320:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4320:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 4) = 0 := by
    have vanishes : (480:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 4)*v 0*v 4) = 0 := by
      linear_combination (-116:ℝ)*m0 + (-64:ℝ)*m1 + (148:ℝ)*m2 + (42:ℝ)*m3 + (222:ℝ)*m4 + (200:ℝ)*m5 + (-105:ℝ)*m6 + (380:ℝ)*m7 + (-20:ℝ)*m8 + (-588:ℝ)*m9 + (180:ℝ)*m10 + (-84:ℝ)*m12 + (-260:ℝ)*m14 + (264:ℝ)*m15 + (264:ℝ)*m16 + (75:ℝ)*m20 + (-265:ℝ)*m21 + (360:ℝ)*m22 + (-60:ℝ)*m23 + (-180:ℝ)*m24 + (-75:ℝ)*m25 + (365:ℝ)*m26 + (-140:ℝ)*m27 + (360:ℝ)*m29 + (-300:ℝ)*m30 + (100:ℝ)*m31 + (1060:ℝ)*m35 + (140:ℝ)*m36 + (140:ℝ)*m37 + (-80:ℝ)*m38 + (60:ℝ)*m40 + (60:ℝ)*m41 + (20:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (480:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (4320:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (4:ℝ)*v 5)*v 0*v 4) = 0 := by
      linear_combination (-2964:ℝ)*m0 + (5312:ℝ)*m1 + (-3884:ℝ)*m2 + (3882:ℝ)*m3 + (2718:ℝ)*m4 + (3528:ℝ)*m5 + (11495:ℝ)*m6 + (-14020:ℝ)*m7 + (4780:ℝ)*m8 + (10164:ℝ)*m9 + (-21420:ℝ)*m10 + (-384:ℝ)*m11 + (-1428:ℝ)*m12 + (1728:ℝ)*m13 + (-6980:ℝ)*m14 + (-312:ℝ)*m15 + (8328:ℝ)*m16 + (-8640:ℝ)*m17 + (-10368:ℝ)*m18 + (-14245:ℝ)*m20 + (-7065:ℝ)*m21 + (7080:ℝ)*m22 + (28740:ℝ)*m23 + (-180:ℝ)*m24 + (5:ℝ)*m25 + (-8835:ℝ)*m26 + (16180:ℝ)*m27 + (-8640:ℝ)*m28 + (-27320:ℝ)*m29 + (6260:ℝ)*m30 + (1380:ℝ)*m31 + (-12960:ℝ)*m32 + (-12960:ℝ)*m33 + (-35100:ℝ)*m35 + (-12660:ℝ)*m36 + (-3060:ℝ)*m37 + (-80:ℝ)*m38 + (60:ℝ)*m40 + (60:ℝ)*m41 + (20:ℝ)*m42 + (-1080:ℝ)*m45 + (-4320:ℝ)*m46 + (4320:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4320:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c1 : ((1:ℝ)*v 0^2 + (-14:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
    have vanishes : (4860:ℝ)*(((1:ℝ)*v 0^2 + (-14:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2)*v 4) = 0 := by
      linear_combination (-17436:ℝ)*m0 + (37268:ℝ)*m1 + (-1316:ℝ)*m2 + (7698:ℝ)*m3 + (10602:ℝ)*m4 + (21312:ℝ)*m5 + (21185:ℝ)*m6 + (-20620:ℝ)*m7 + (41440:ℝ)*m8 + (8796:ℝ)*m9 + (-65430:ℝ)*m10 + (18444:ℝ)*m11 + (2928:ℝ)*m12 + (-8748:ℝ)*m13 + (-8300:ℝ)*m14 + (37092:ℝ)*m15 + (17652:ℝ)*m16 + (19440:ℝ)*m17 + (21708:ℝ)*m18 + (-35335:ℝ)*m20 + (-31995:ℝ)*m21 + (42360:ℝ)*m22 + (67980:ℝ)*m23 + (-19080:ℝ)*m24 + (-11545:ℝ)*m25 + (18975:ℝ)*m26 + (34660:ℝ)*m27 + (-19440:ℝ)*m28 + (-80840:ℝ)*m29 + (-9340:ℝ)*m30 + (6420:ℝ)*m31 + (-38880:ℝ)*m32 + (19440:ℝ)*m34 + (-52020:ℝ)*m35 + (-35340:ℝ)*m36 + (3060:ℝ)*m37 + (3100:ℝ)*m38 + (540:ℝ)*m39 + (-4080:ℝ)*m40 + (-7320:ℝ)*m41 + (-4420:ℝ)*m42 + (3240:ℝ)*m43 + (-19440:ℝ)*m46 + (19440:ℝ)*m47 + (-9720:ℝ)*m48 + (-3240:ℝ)*m49 + (1620:ℝ)*m50 + (1620:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4860:ℝ) ≠ 0) (mul_ne_zero bad nz4)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram632
#print axioms Erdos132.NineIntegralGram632.spectrum
