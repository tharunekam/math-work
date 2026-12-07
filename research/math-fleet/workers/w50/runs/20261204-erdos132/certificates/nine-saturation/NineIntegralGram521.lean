import NineGramPencil

namespace Erdos132.NineIntegralGram521
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 521. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4e10922ca044a9068505b863688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-9:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 4-v 0)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 5) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 1-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 4-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 1-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 1-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 0) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 3-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 1-v 5) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 1-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 3-v 1) (v 2+v 4-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 1-v 5) (v 2+v 0-v 3) (v 2+v 3-v 1) (v 2+v 1-v 2)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 3-v 1) (v 2+v 4-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 4-v 2) (v 1+v 1-v 5) (v 2+v 0-v 3) (v 2+v 4-v 0) (v 2+v 1-v 2)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 4-v 2) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 4-v 0) (v 2+v 4-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 1-v 5) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 4-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 1-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 1-v 2)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 3-v 1)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 2) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 1-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 5) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 1-v 2)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 4) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 4-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 0) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 1-v 3) (v 2+v 3-v 1) (v 2+v 4-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 0) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 4) (v 2+v 1-v 3) (v 2+v 3-v 1) (v 2+v 4-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 5) (v 0+v 1-v 0) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 1-v 5) (v 2+v 1-v 3) (v 2+v 4-v 0) (v 2+v 1-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 4-v 4) (v 2+v 1-v 3) (v 2+v 4-v 0) (v 2+v 4-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 0) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 1-v 5) (v 1+v 4-v 4) (v 2+v 1-v 3) (v 2+v 1-v 2) (v 2+v 4-v 1)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 1+v 4-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 1)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 3) (v 0+v 4-v 5) (v 0+v 1-v 0) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 1+v 1-v 5) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 2+v 1-v 2)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 2-v 3) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 1+v 4-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 2+v 4-v 1)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 3-v 1) (v 0+v 4-v 5) (v 0+v 1-v 0) (v 1+v 3-v 0) (v 1+v 4-v 2) (v 1+v 1-v 5) (v 2+v 3-v 0) (v 2+v 4-v 0) (v 2+v 1-v 2)=0 at m39
  unfold cofactor at m39
  have m40 := minor real 1 2 3 4 6 8
  change cofactor (v 0+v 3-v 1) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 3-v 0) (v 1+v 4-v 2) (v 1+v 4-v 4) (v 2+v 3-v 0) (v 2+v 4-v 0) (v 2+v 4-v 1)=0 at m40
  unfold cofactor at m40
  have m41 := minor real 1 2 3 5 6 8
  change cofactor (v 0+v 3-v 0) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 1+v 4-v 4) (v 2+v 3-v 1) (v 2+v 4-v 0) (v 2+v 4-v 1)=0 at m41
  unfold cofactor at m41
  have m42 := minor real 1 2 3 6 7 8
  change cofactor (v 0+v 4-v 5) (v 0+v 1-v 0) (v 0+v 4-v 2) (v 1+v 4-v 2) (v 1+v 1-v 5) (v 1+v 4-v 4) (v 2+v 4-v 0) (v 2+v 1-v 2) (v 2+v 4-v 1)=0 at m42
  unfold cofactor at m42
  have m43 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 4-v 2) (v 1+v 1-v 5) (v 3+v 0-v 1) (v 3+v 4-v 1) (v 3+v 1-v 2)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 4-v 2) (v 1+v 4-v 4) (v 3+v 0-v 1) (v 3+v 4-v 1) (v 3+v 4-v 2)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 4+v 0-v 5) (v 4+v 1-v 2) (v 4+v 4-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 6 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 4-v 2) (v 4+v 0-v 5) (v 4+v 3-v 1) (v 4+v 4-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 6 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 5) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 4+v 0-v 5) (v 4+v 3-v 2) (v 4+v 4-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m49 := minor real 1 2 6 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 4-v 2) (v 1+v 4-v 4) (v 4+v 0-v 5) (v 4+v 4-v 8) (v 4+v 4-v 3)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 1 2 6 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 1-v 5) (v 1+v 4-v 4) (v 4+v 0-v 5) (v 4+v 1-v 4) (v 4+v 4-v 3)=0 at m50
  simp only [cofactor,zero] at m50
  have m51 := minor real 1 2 6 2 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 5) (v 0+v 1-v 0) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 1-v 5) (v 4+v 1-v 2) (v 4+v 4-v 8) (v 4+v 1-v 4)=0 at m51
  simp only [cofactor,zero] at m51
  have m52 := minor real 1 2 6 2 6 8
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 4-v 4) (v 4+v 1-v 2) (v 4+v 4-v 8) (v 4+v 4-v 3)=0 at m52
  simp only [cofactor,zero] at m52
  have m53 := minor real 1 6 7 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 1-v 0) (v 4+v 0-v 5) (v 4+v 4-v 8) (v 4+v 1-v 4) (v 1+v 0-v 0) (v 1+v 4-v 4) (v 1+v 1-v 8)=0 at m53
  simp only [cofactor,zero] at m53
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (1152:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (2276:ℝ)*m0 + (-137002:ℝ)*m1 + (-48348:ℝ)*m2 + (84488:ℝ)*m3 + (-7046:ℝ)*m4 + (17094:ℝ)*m5 + (-81097:ℝ)*m6 + (-37188:ℝ)*m7 + (72838:ℝ)*m8 + (4082:ℝ)*m9 + (4808:ℝ)*m10 + (-25095:ℝ)*m11 + (-79383:ℝ)*m12 + (-2151:ℝ)*m13 + (-8476:ℝ)*m14 + (-31312:ℝ)*m15 + (13966:ℝ)*m16 + (-34452:ℝ)*m17 + (15216:ℝ)*m18 + (-6000:ℝ)*m19 + (25392:ℝ)*m20 + (58947:ℝ)*m21 + (12670:ℝ)*m22 + (11370:ℝ)*m23 + (5172:ℝ)*m24 + (-41950:ℝ)*m25 + (24525:ℝ)*m26 + (26625:ℝ)*m27 + (10137:ℝ)*m28 + (38090:ℝ)*m29 + (35820:ℝ)*m30 + (34878:ℝ)*m31 + (-8736:ℝ)*m32 + (15120:ℝ)*m33 + (-16872:ℝ)*m34 + (50814:ℝ)*m35 + (-32212:ℝ)*m36 + (-7632:ℝ)*m37 + (-4944:ℝ)*m38 + (9648:ℝ)*m39 + (-3288:ℝ)*m40 + (-2040:ℝ)*m41 + (288:ℝ)*m42 + (-3936:ℝ)*m43 + (576:ℝ)*m44 + (-720:ℝ)*m45 + (672:ℝ)*m46 + (-1440:ℝ)*m47 + (-288:ℝ)*m49 + (2304:ℝ)*m50 + (2016:ℝ)*m51 + (288:ℝ)*m52 + (-576:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1152:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (1920:ℝ)*(((-7:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (13276:ℝ)*m0 + (-748578:ℝ)*m1 + (-256076:ℝ)*m2 + (458184:ℝ)*m3 + (-34790:ℝ)*m4 + (88822:ℝ)*m5 + (-447241:ℝ)*m6 + (-199604:ℝ)*m7 + (399094:ℝ)*m8 + (24930:ℝ)*m9 + (25688:ℝ)*m10 + (-144503:ℝ)*m11 + (-433679:ℝ)*m12 + (-12655:ℝ)*m13 + (-41180:ℝ)*m14 + (-171856:ℝ)*m15 + (76830:ℝ)*m16 + (-184820:ℝ)*m17 + (82160:ℝ)*m18 + (-34320:ℝ)*m19 + (141360:ℝ)*m20 + (317899:ℝ)*m21 + (66462:ℝ)*m22 + (62826:ℝ)*m23 + (26132:ℝ)*m24 + (-224558:ℝ)*m25 + (140493:ℝ)*m26 + (145161:ℝ)*m27 + (56865:ℝ)*m28 + (201530:ℝ)*m29 + (196956:ℝ)*m30 + (187550:ℝ)*m31 + (-46880:ℝ)*m32 + (83600:ℝ)*m33 + (-94440:ℝ)*m34 + (278318:ℝ)*m35 + (-172100:ℝ)*m36 + (-41040:ℝ)*m37 + (-27760:ℝ)*m38 + (51760:ℝ)*m39 + (-16760:ℝ)*m40 + (-11160:ℝ)*m41 + (1440:ℝ)*m42 + (-21600:ℝ)*m43 + (2880:ℝ)*m44 + (-3600:ℝ)*m45 + (2720:ℝ)*m46 + (-7840:ℝ)*m47 + (-1440:ℝ)*m49 + (11520:ℝ)*m50 + (10080:ℝ)*m51 + (1440:ℝ)*m52 + (-2880:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1920:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (576:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (2472:ℝ)*m0 + (-135290:ℝ)*m1 + (-46704:ℝ)*m2 + (83056:ℝ)*m3 + (-6494:ℝ)*m4 + (16166:ℝ)*m5 + (-80505:ℝ)*m6 + (-36348:ℝ)*m7 + (72102:ℝ)*m8 + (4322:ℝ)*m9 + (4648:ℝ)*m10 + (-25671:ℝ)*m11 + (-78407:ℝ)*m12 + (-2367:ℝ)*m13 + (-7644:ℝ)*m14 + (-31008:ℝ)*m15 + (13918:ℝ)*m16 + (-33660:ℝ)*m17 + (15216:ℝ)*m18 + (-6096:ℝ)*m19 + (25488:ℝ)*m20 + (57791:ℝ)*m21 + (12294:ℝ)*m22 + (11330:ℝ)*m23 + (4660:ℝ)*m24 + (-41038:ℝ)*m25 + (24945:ℝ)*m26 + (26297:ℝ)*m27 + (10377:ℝ)*m28 + (36818:ℝ)*m29 + (35540:ℝ)*m30 + (34086:ℝ)*m31 + (-8736:ℝ)*m32 + (15120:ℝ)*m33 + (-16968:ℝ)*m34 + (50286:ℝ)*m35 + (-31388:ℝ)*m36 + (-7536:ℝ)*m37 + (-5040:ℝ)*m38 + (9456:ℝ)*m39 + (-3096:ℝ)*m40 + (-2040:ℝ)*m41 + (288:ℝ)*m42 + (-3936:ℝ)*m43 + (576:ℝ)*m44 + (-624:ℝ)*m45 + (480:ℝ)*m46 + (-1440:ℝ)*m47 + (-288:ℝ)*m49 + (2304:ℝ)*m50 + (2016:ℝ)*m51 + (288:ℝ)*m52 + (-576:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (576:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (5760:ℝ)*(((-13:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (77684:ℝ)*m0 + (-4465862:ℝ)*m1 + (-1519284:ℝ)*m2 + (2733736:ℝ)*m3 + (-229650:ℝ)*m4 + (532018:ℝ)*m5 + (-2666539:ℝ)*m6 + (-1184076:ℝ)*m7 + (2376226:ℝ)*m8 + (136710:ℝ)*m9 + (149992:ℝ)*m10 + (-863637:ℝ)*m11 + (-2581981:ℝ)*m12 + (-66045:ℝ)*m13 + (-251380:ℝ)*m14 + (-1023184:ℝ)*m15 + (454650:ℝ)*m16 + (-1098060:ℝ)*m17 + (494160:ℝ)*m18 + (-198480:ℝ)*m19 + (826320:ℝ)*m20 + (1899841:ℝ)*m21 + (390058:ℝ)*m22 + (361774:ℝ)*m23 + (167228:ℝ)*m24 + (-1329402:ℝ)*m25 + (839847:ℝ)*m26 + (870139:ℝ)*m27 + (325875:ℝ)*m28 + (1203630:ℝ)*m29 + (1166884:ℝ)*m30 + (1115610:ℝ)*m31 + (-284640:ℝ)*m32 + (486960:ℝ)*m33 + (-550200:ℝ)*m34 + (1651242:ℝ)*m35 + (-1022300:ℝ)*m36 + (-245040:ℝ)*m37 + (-161520:ℝ)*m38 + (306960:ℝ)*m39 + (-99720:ℝ)*m40 + (-63720:ℝ)*m41 + (10080:ℝ)*m42 + (-128160:ℝ)*m43 + (20160:ℝ)*m44 + (-23280:ℝ)*m45 + (15840:ℝ)*m46 + (-46560:ℝ)*m47 + (-10080:ℝ)*m49 + (74880:ℝ)*m50 + (64800:ℝ)*m51 + (10080:ℝ)*m52 + (-17280:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (5760:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-9:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (5760:ℝ)*(((-9:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (54188:ℝ)*m0 + (-3179594:ℝ)*m1 + (-1055748:ℝ)*m2 + (1943992:ℝ)*m3 + (-165030:ℝ)*m4 + (359926:ℝ)*m5 + (-1908133:ℝ)*m6 + (-825372:ℝ)*m7 + (1697182:ℝ)*m8 + (93690:ℝ)*m9 + (103864:ℝ)*m10 + (-639699:ℝ)*m11 + (-1842187:ℝ)*m12 + (-34275:ℝ)*m13 + (-162340:ℝ)*m14 + (-734128:ℝ)*m15 + (327750:ℝ)*m16 + (-766140:ℝ)*m17 + (337200:ℝ)*m18 + (-143040:ℝ)*m19 + (585840:ℝ)*m20 + (1342567:ℝ)*m21 + (267646:ℝ)*m22 + (247498:ℝ)*m23 + (126596:ℝ)*m24 + (-916014:ℝ)*m25 + (620409:ℝ)*m26 + (626173:ℝ)*m27 + (219045:ℝ)*m28 + (830490:ℝ)*m29 + (838228:ℝ)*m30 + (779190:ℝ)*m31 + (-192480:ℝ)*m32 + (344400:ℝ)*m33 + (-385320:ℝ)*m34 + (1172694:ℝ)*m35 + (-711020:ℝ)*m36 + (-168720:ℝ)*m37 + (-114720:ℝ)*m38 + (213360:ℝ)*m39 + (-66600:ℝ)*m40 + (-45000:ℝ)*m41 + (4320:ℝ)*m42 + (-87840:ℝ)*m43 + (11520:ℝ)*m44 + (-14640:ℝ)*m45 + (10080:ℝ)*m46 + (-29280:ℝ)*m47 + (-4320:ℝ)*m49 + (46080:ℝ)*m50 + (41760:ℝ)*m51 + (4320:ℝ)*m52 + (-11520:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (5760:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram521
#print axioms Erdos132.NineIntegralGram521.spectrum
