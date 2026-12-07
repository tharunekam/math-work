import NineGramPencil

namespace Erdos132.NineIntegralGram379
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 379. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x1081956036151015422c313488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (7:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (7:ℝ)*v 2) = 0 ∧
    ((-9:ℝ)*v 0 + (7:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (7:ℝ)*v 4) = 0 ∧
    ((-13:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 2-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 3-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 2-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 4-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 1-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 0) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 2) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 2-v 4) (v 2+v 3-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 2-v 4) (v 2+v 2-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 4-v 2) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 2-v 4) (v 2+v 4-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 2-v 4) (v 2+v 1-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 3-v 5) (v 2+v 2-v 1)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 3-v 5) (v 2+v 4-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 3-v 5) (v 2+v 1-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 0-v 4) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 0-v 5) (v 2+v 2-v 1) (v 2+v 4-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 2-v 1) (v 2+v 1-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 4-v 2) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 4-v 0) (v 2+v 1-v 4)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 2-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 2-v 0) (v 2+v 1-v 0) (v 2+v 2-v 8) (v 2+v 2-v 4)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 1-v 0) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 2-v 4) (v 2+v 1-v 0) (v 2+v 2-v 8) (v 2+v 2-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 4-v 2) (v 2+v 1-v 0) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 0) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 1-v 0) (v 2+v 2-v 4) (v 2+v 3-v 5)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 0) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 2-v 4) (v 2+v 1-v 0) (v 2+v 2-v 4) (v 2+v 2-v 1)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 0) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 4-v 2) (v 2+v 1-v 0) (v 2+v 2-v 4) (v 2+v 4-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 0) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 2-v 4) (v 2+v 1-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 2+v 1-v 0) (v 2+v 3-v 5) (v 2+v 2-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 1-v 0) (v 2+v 3-v 5) (v 2+v 4-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 3-v 5) (v 2+v 1-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 1-v 0) (v 2+v 2-v 1) (v 2+v 4-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 2-v 1) (v 2+v 1-v 4)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 0) (v 0+v 3-v 1) (v 1+v 2-v 0) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 2-v 4) (v 2+v 3-v 5)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 0) (v 0+v 2-v 4) (v 1+v 2-v 0) (v 1+v 2-v 0) (v 1+v 2-v 4) (v 2+v 2-v 8) (v 2+v 2-v 4) (v 2+v 2-v 1)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 0) (v 0+v 4-v 2) (v 1+v 2-v 0) (v 1+v 2-v 0) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 2-v 4) (v 2+v 4-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 2-v 4) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 2-v 1)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 4-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 1-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 0) (v 2+v 3-v 5) (v 2+v 1-v 3)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 2 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 3-v 5) (v 2+v 1-v 3)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 3 5 8
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 2-v 4) (v 2+v 3-v 5) (v 2+v 1-v 3)=0 at m43
  unfold cofactor at m43
  have m44 := minor real 1 2 4 4 5 8
  change cofactor (v 0+v 2-v 0) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 1-v 3)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 5 6 8
  change cofactor (v 0+v 3-v 1) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 1+v 3-v 2) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 3-v 5) (v 2+v 2-v 2) (v 2+v 1-v 3)=0 at m45
  unfold cofactor at m45
  have m46 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 0) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 4) (v 2+v 0-v 0) (v 2+v 2-v 4) (v 2+v 2-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 0-v 0) (v 2+v 2-v 4) (v 2+v 3-v 5)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 1) (v 2+v 0-v 0) (v 2+v 2-v 4) (v 2+v 2-v 2)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 1-v 4) (v 2+v 0-v 0) (v 2+v 2-v 4) (v 2+v 1-v 3)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 1 3 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 2-v 4) (v 2+v 0-v 5) (v 2+v 2-v 4) (v 2+v 2-v 1) (v 2+v 0-v 0) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m50
  simp only [cofactor,zero] at m50
  have m51 := minor real 1 3 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 2+v 0-v 5) (v 2+v 3-v 5) (v 2+v 1-v 4) (v 2+v 0-v 0) (v 2+v 3-v 5) (v 2+v 1-v 3)=0 at m51
  simp only [cofactor,zero] at m51
  have m52 := minor real 1 3 4 3 5 8
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 1-v 4) (v 2+v 2-v 4) (v 2+v 3-v 5) (v 2+v 1-v 3)=0 at m52
  simp only [cofactor,zero] at m52
  have c1 : ((-4:ℝ)*v 0 + (7:ℝ)*v 1) = 0 := by
    have vanishes : (12480:ℝ)*(((-4:ℝ)*v 0 + (7:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (-18466:ℝ)*m0 + (53550:ℝ)*m1 + (-26832:ℝ)*m2 + (-90601:ℝ)*m3 + (36822:ℝ)*m4 + (11293:ℝ)*m5 + (51491:ℝ)*m6 + (572:ℝ)*m7 + (-100140:ℝ)*m8 + (11784:ℝ)*m9 + (-51016:ℝ)*m10 + (-10660:ℝ)*m11 + (61749:ℝ)*m12 + (23890:ℝ)*m13 + (77443:ℝ)*m14 + (-3796:ℝ)*m15 + (-28756:ℝ)*m16 + (-11908:ℝ)*m17 + (-44031:ℝ)*m18 + (-98143:ℝ)*m19 + (-3795:ℝ)*m20 + (65041:ℝ)*m21 + (27404:ℝ)*m22 + (-58911:ℝ)*m23 + (19314:ℝ)*m24 + (20195:ℝ)*m25 + (15860:ℝ)*m26 + (44625:ℝ)*m27 + (-3974:ℝ)*m28 + (4027:ℝ)*m29 + (36972:ℝ)*m30 + (-6500:ℝ)*m31 + (28548:ℝ)*m32 + (13632:ℝ)*m33 + (2076:ℝ)*m34 + (-40560:ℝ)*m35 + (-39222:ℝ)*m36 + (8134:ℝ)*m37 + (-45656:ℝ)*m38 + (15600:ℝ)*m39 + (-28184:ℝ)*m40 + (-6240:ℝ)*m41 + (-6240:ℝ)*m42 + (24960:ℝ)*m44 + (12480:ℝ)*m45 + (4160:ℝ)*m46 + (-20800:ℝ)*m48 + (-12480:ℝ)*m49 + (16640:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12480:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (7:ℝ)*v 2) = 0 := by
    have vanishes : (520:ℝ)*(((-1:ℝ)*v 0 + (7:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (-9863:ℝ)*m0 + (29365:ℝ)*m1 + (-416:ℝ)*m2 + (-9548:ℝ)*m3 + (2596:ℝ)*m4 + (-20546:ℝ)*m5 + (5093:ℝ)*m6 + (1716:ℝ)*m7 + (-10655:ℝ)*m8 + (-3358:ℝ)*m9 + (-26838:ℝ)*m10 + (-1040:ℝ)*m11 + (8182:ℝ)*m12 + (17245:ℝ)*m13 + (29539:ℝ)*m14 + (1352:ℝ)*m15 + (-728:ℝ)*m16 + (676:ℝ)*m17 + (-9243:ℝ)*m18 + (8181:ℝ)*m19 + (13710:ℝ)*m20 + (68:ℝ)*m21 + (2132:ℝ)*m22 + (4707:ℝ)*m23 + (-123:ℝ)*m24 + (1855:ℝ)*m25 + (260:ℝ)*m26 + (-17920:ℝ)*m27 + (3828:ℝ)*m28 + (-2234:ℝ)*m29 + (-104:ℝ)*m30 + (520:ℝ)*m31 + (104:ℝ)*m32 + (-4499:ℝ)*m33 + (-7247:ℝ)*m34 + (260:ℝ)*m35 + (20584:ℝ)*m36 + (-4088:ℝ)*m37 + (-2288:ℝ)*m38 + (-520:ℝ)*m39 + (-2652:ℝ)*m40 + (-520:ℝ)*m41 + (-520:ℝ)*m42 + (-1560:ℝ)*m44 + (-2600:ℝ)*m45 + (-260:ℝ)*m46 + (-520:ℝ)*m48 + (-1040:ℝ)*m49 + (-1040:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (520:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-9:ℝ)*v 0 + (7:ℝ)*v 3) = 0 := by
    have vanishes : (24960:ℝ)*(((-9:ℝ)*v 0 + (7:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (-211582:ℝ)*m0 + (33810:ℝ)*m1 + (43056:ℝ)*m2 + (313733:ℝ)*m3 + (20274:ℝ)*m4 + (-253769:ℝ)*m5 + (-220543:ℝ)*m6 + (-254956:ℝ)*m7 + (716340:ℝ)*m8 + (-69192:ℝ)*m9 + (-244552:ℝ)*m10 + (-21580:ℝ)*m11 + (-525537:ℝ)*m12 + (-122690:ℝ)*m13 + (116881:ℝ)*m14 + (-198172:ℝ)*m15 + (38948:ℝ)*m16 + (-267436:ℝ)*m17 + (343083:ℝ)*m18 + (758699:ℝ)*m19 + (230775:ℝ)*m20 + (289027:ℝ)*m21 + (-35932:ℝ)*m22 + (45963:ℝ)*m23 + (-223362:ℝ)*m24 + (261905:ℝ)*m25 + (114140:ℝ)*m26 + (-170205:ℝ)*m27 + (369742:ℝ)*m28 + (-152591:ℝ)*m29 + (-43836:ℝ)*m30 + (-61100:ℝ)*m31 + (-21684:ℝ)*m32 + (-68856:ℝ)*m33 + (-261348:ℝ)*m34 + (-40560:ℝ)*m35 + (153726:ℝ)*m36 + (-365582:ℝ)*m37 + (229528:ℝ)*m38 + (15600:ℝ)*m39 + (177112:ℝ)*m40 + (-6240:ℝ)*m41 + (-6240:ℝ)*m42 + (-174720:ℝ)*m43 + (112320:ℝ)*m44 + (-74880:ℝ)*m45 + (4160:ℝ)*m46 + (-87360:ℝ)*m47 + (241280:ℝ)*m48 + (74880:ℝ)*m49 + (16640:ℝ)*m50 + (-87360:ℝ)*m51 + (87360:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24960:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (7:ℝ)*v 4) = 0 := by
    have vanishes : (12480:ℝ)*(((-3:ℝ)*v 0 + (7:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (18466:ℝ)*m0 + (77490:ℝ)*m1 + (26832:ℝ)*m2 + (-40439:ℝ)*m3 + (6858:ℝ)*m4 + (-98653:ℝ)*m5 + (-7811:ℝ)*m6 + (-572:ℝ)*m7 + (56460:ℝ)*m8 + (31896:ℝ)*m9 + (-80024:ℝ)*m10 + (10660:ℝ)*m11 + (-18069:ℝ)*m12 + (-23890:ℝ)*m13 + (53597:ℝ)*m14 + (3796:ℝ)*m15 + (28756:ℝ)*m16 + (11908:ℝ)*m17 + (351:ℝ)*m18 + (98143:ℝ)*m19 + (47475:ℝ)*m20 + (22319:ℝ)*m21 + (59956:ℝ)*m22 + (-72129:ℝ)*m23 + (-19314:ℝ)*m24 + (-20195:ℝ)*m25 + (-15860:ℝ)*m26 + (-44625:ℝ)*m27 + (3974:ℝ)*m28 + (-4027:ℝ)*m29 + (6708:ℝ)*m30 + (6500:ℝ)*m31 + (15132:ℝ)*m32 + (-13632:ℝ)*m33 + (-45756:ℝ)*m34 + (40560:ℝ)*m35 + (39222:ℝ)*m36 + (-8134:ℝ)*m37 + (1976:ℝ)*m38 + (-15600:ℝ)*m39 + (-15496:ℝ)*m40 + (6240:ℝ)*m41 + (6240:ℝ)*m42 + (-24960:ℝ)*m44 + (-12480:ℝ)*m45 + (-4160:ℝ)*m46 + (20800:ℝ)*m48 + (12480:ℝ)*m49 + (-16640:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12480:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-13:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
    have vanishes : (6240:ℝ)*(((-13:ℝ)*v 0 + (7:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (242746:ℝ)*m0 + (-422310:ℝ)*m1 + (4992:ℝ)*m2 + (57211:ℝ)*m3 + (28278:ℝ)*m4 + (157337:ℝ)*m5 + (-165101:ℝ)*m6 + (54028:ℝ)*m7 + (268560:ℝ)*m8 + (124296:ℝ)*m9 + (364336:ℝ)*m10 + (21580:ℝ)*m11 + (-218199:ℝ)*m12 + (-343930:ℝ)*m13 + (-504373:ℝ)*m14 + (36556:ℝ)*m15 + (-4004:ℝ)*m16 + (66508:ℝ)*m17 + (112281:ℝ)*m18 + (19393:ℝ)*m19 + (-172815:ℝ)*m20 + (21269:ℝ)*m21 + (49036:ℝ)*m22 + (-185319:ℝ)*m23 + (-33594:ℝ)*m24 + (-72485:ℝ)*m25 + (-48620:ℝ)*m26 + (255045:ℝ)*m27 + (-63646:ℝ)*m28 + (72623:ℝ)*m29 + (-4212:ℝ)*m30 + (17420:ℝ)*m31 + (-39468:ℝ)*m32 + (74988:ℝ)*m33 + (54624:ℝ)*m34 + (62400:ℝ)*m35 + (-283758:ℝ)*m36 + (59486:ℝ)*m37 + (-19864:ℝ)*m38 + (-15600:ℝ)*m39 + (6344:ℝ)*m40 + (6240:ℝ)*m41 + (6240:ℝ)*m42 + (-24960:ℝ)*m44 + (-12480:ℝ)*m45 + (17680:ℝ)*m46 + (-22880:ℝ)*m48 + (12480:ℝ)*m49 + (27040:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6240:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram379
#print axioms Erdos132.NineIntegralGram379.spectrum
