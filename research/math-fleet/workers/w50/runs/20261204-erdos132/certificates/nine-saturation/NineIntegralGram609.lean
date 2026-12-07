import NineGramPencil

namespace Erdos132.NineIntegralGram609
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 609. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8ad51dae93648db48a7256e4688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-49:ℝ)*v 0 + (67:ℝ)*v 1) = 0 ∧
    ((-31:ℝ)*v 0 + (67:ℝ)*v 2) = 0 ∧
    ((-13:ℝ)*v 0 + (67:ℝ)*v 3) = 0 ∧
    ((-27:ℝ)*v 0 + (67:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (67:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz4 : v 4 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 4) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 2+v 0-v 4) (v 2+v 1-v 2) (v 2+v 3-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 1-v 2) (v 2+v 4-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 1-v 2) (v 2+v 4-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 1-v 2) (v 2+v 3-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 1-v 2) (v 2+v 3-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 3-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 3) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 5) (v 1+v 3-v 3) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 4-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 3-v 3) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 4-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 3-v 3) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 3-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 3-v 3) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 3-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 4-v 3) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 4-v 5) (v 2+v 4-v 1)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 4-v 3) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 4-v 5) (v 2+v 3-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 4-v 3) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 4-v 5) (v 2+v 3-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 4-v 3) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 4-v 1) (v 2+v 3-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 4-v 3) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 4-v 1) (v 2+v 3-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 3-v 4) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 3-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 3) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 3) (v 2+v 1-v 2) (v 2+v 3-v 4) (v 2+v 4-v 5)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 3) (v 2+v 1-v 2) (v 2+v 3-v 4) (v 2+v 4-v 1)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 3-v 4) (v 2+v 1-v 2) (v 2+v 3-v 4) (v 2+v 3-v 1)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 3-v 4) (v 2+v 1-v 2) (v 2+v 3-v 4) (v 2+v 3-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 3) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 1+v 4-v 3) (v 2+v 1-v 2) (v 2+v 4-v 5) (v 2+v 4-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 1+v 3-v 4) (v 2+v 1-v 2) (v 2+v 4-v 5) (v 2+v 3-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 2-v 2) (v 1+v 3-v 3) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4) (v 2+v 4-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 4) (v 0+v 4-v 3) (v 0+v 4-v 2) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 4-v 5) (v 2+v 4-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 4) (v 0+v 4-v 3) (v 0+v 3-v 1) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 1+v 3-v 4) (v 2+v 2-v 8) (v 2+v 4-v 5) (v 2+v 3-v 1)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 4) (v 0+v 4-v 3) (v 0+v 3-v 2) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 1+v 3-v 4) (v 2+v 2-v 8) (v 2+v 4-v 5) (v 2+v 3-v 5)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 3) (v 0+v 4-v 2) (v 1+v 3-v 3) (v 1+v 4-v 3) (v 1+v 4-v 3) (v 2+v 3-v 4) (v 2+v 4-v 5) (v 2+v 4-v 1)=0 at m36
  unfold cofactor at m36
  have m37 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 3+v 0-v 4) (v 3+v 1-v 3) (v 3+v 3-v 8)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 3+v 0-v 4) (v 3+v 1-v 3) (v 3+v 4-v 3)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 3-v 3) (v 3+v 0-v 4) (v 3+v 2-v 4) (v 3+v 3-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have m41 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 4) (v 3+v 0-v 4) (v 3+v 2-v 4) (v 3+v 3-v 8)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 5) (v 3+v 0-v 4) (v 3+v 2-v 4) (v 3+v 4-v 3)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 1) (v 3+v 0-v 4) (v 3+v 2-v 4) (v 3+v 4-v 5)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 3+v 0-v 4) (v 3+v 2-v 4) (v 3+v 3-v 5)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 3+v 0-v 4) (v 3+v 2-v 4) (v 3+v 3-v 3)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 3 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 4-v 5) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 4-v 3)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 4-v 1) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 4-v 5)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 3-v 1) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 3-v 5)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 3 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 3-v 5) (v 3+v 0-v 4) (v 3+v 3-v 8) (v 3+v 3-v 3)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 1 3 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 4-v 2) (v 2+v 0-v 4) (v 2+v 4-v 5) (v 2+v 4-v 1) (v 3+v 0-v 4) (v 3+v 4-v 3) (v 3+v 4-v 5)=0 at m50
  simp only [cofactor,zero] at m50
  have c1 : ((-49:ℝ)*v 0 + (67:ℝ)*v 1) = 0 := by
    have vanishes : (8:ℝ)*(((-49:ℝ)*v 0 + (67:ℝ)*v 1)*v 0*v 4) = 0 := by
      linear_combination (94:ℝ)*m0 + (598:ℝ)*m1 + (-152:ℝ)*m2 + (412:ℝ)*m3 + (-2222:ℝ)*m4 + (152:ℝ)*m5 + (742:ℝ)*m6 + (-2136:ℝ)*m7 + (1230:ℝ)*m8 + (926:ℝ)*m9 + (-1758:ℝ)*m10 + (3208:ℝ)*m11 + (-1522:ℝ)*m12 + (1008:ℝ)*m13 + (510:ℝ)*m14 + (442:ℝ)*m15 + (-1364:ℝ)*m16 + (2636:ℝ)*m17 + (732:ℝ)*m18 + (-1840:ℝ)*m19 + (798:ℝ)*m20 + (-352:ℝ)*m21 + (-21:ℝ)*m22 + (203:ℝ)*m23 + (996:ℝ)*m24 + (-826:ℝ)*m25 + (-43:ℝ)*m26 + (1317:ℝ)*m27 + (-4032:ℝ)*m28 + (1182:ℝ)*m29 + (-376:ℝ)*m30 + (1020:ℝ)*m31 + (62:ℝ)*m32 + (386:ℝ)*m33 + (-24:ℝ)*m34 + (-132:ℝ)*m35 + (280:ℝ)*m36 + (-266:ℝ)*m37 + (1204:ℝ)*m38 + (-28:ℝ)*m39 + (48:ℝ)*m41 + (-324:ℝ)*m42 + (-48:ℝ)*m43 + (-32:ℝ)*m44 + (48:ℝ)*m45 + (-280:ℝ)*m46 + (164:ℝ)*m47 + (16:ℝ)*m48 + (64:ℝ)*m49 + (-148:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c2 : ((-31:ℝ)*v 0 + (67:ℝ)*v 2) = 0 := by
    have vanishes : (576:ℝ)*(((-31:ℝ)*v 0 + (67:ℝ)*v 2)*v 0*v 4) = 0 := by
      linear_combination (-4554:ℝ)*m0 + (96430:ℝ)*m1 + (-26444:ℝ)*m2 + (144954:ℝ)*m3 + (-465894:ℝ)*m4 + (26444:ℝ)*m5 + (81656:ℝ)*m6 + (-436358:ℝ)*m7 + (234405:ℝ)*m8 + (197128:ℝ)*m9 + (-272649:ℝ)*m10 + (676754:ℝ)*m11 + (-352431:ℝ)*m12 + (196072:ℝ)*m13 + (18835:ℝ)*m14 + (143177:ℝ)*m15 + (-295844:ℝ)*m16 + (484573:ℝ)*m17 + (143330:ℝ)*m18 + (-314875:ℝ)*m19 + (142650:ℝ)*m20 + (33531:ℝ)*m21 + (-42085:ℝ)*m22 + (-7618:ℝ)*m23 + (210960:ℝ)*m24 + (-194788:ℝ)*m25 + (9084:ℝ)*m26 + (324117:ℝ)*m27 + (-821808:ℝ)*m28 + (281964:ℝ)*m29 + (-28215:ℝ)*m30 + (199944:ℝ)*m31 + (-169560:ℝ)*m32 + (-2304:ℝ)*m33 + (11016:ℝ)*m34 + (-27048:ℝ)*m35 + (30672:ℝ)*m36 + (-25038:ℝ)*m37 + (166140:ℝ)*m38 + (-37800:ℝ)*m39 + (31032:ℝ)*m41 + (-99720:ℝ)*m42 + (-35856:ℝ)*m43 + (14688:ℝ)*m44 + (35856:ℝ)*m45 + (-30672:ℝ)*m46 + (18792:ℝ)*m47 + (-7344:ℝ)*m48 + (18864:ℝ)*m49 + (-16488:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (576:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c3 : ((-13:ℝ)*v 0 + (67:ℝ)*v 3) = 0 := by
    have vanishes : (192:ℝ)*(((-13:ℝ)*v 0 + (67:ℝ)*v 3)*v 0*v 4) = 0 := by
      linear_combination (-2478:ℝ)*m0 + (-18182:ℝ)*m1 + (2188:ℝ)*m2 + (-28626:ℝ)*m3 + (96894:ℝ)*m4 + (-2188:ℝ)*m5 + (-23224:ℝ)*m6 + (88078:ℝ)*m7 + (-54753:ℝ)*m8 + (-39992:ℝ)*m9 + (68997:ℝ)*m10 + (-138730:ℝ)*m11 + (75939:ℝ)*m12 + (-40520:ℝ)*m13 + (-16679:ℝ)*m14 + (-23317:ℝ)*m15 + (58036:ℝ)*m16 + (-105209:ℝ)*m17 + (-30778:ℝ)*m18 + (73679:ℝ)*m19 + (-32994:ℝ)*m20 + (11841:ℝ)*m21 + (-3991:ℝ)*m22 + (-3742:ℝ)*m23 + (-40848:ℝ)*m24 + (36740:ℝ)*m25 + (10572:ℝ)*m26 + (-67785:ℝ)*m27 + (169584:ℝ)*m28 + (-52380:ℝ)*m29 + (12123:ℝ)*m30 + (-43944:ℝ)*m31 + (-3576:ℝ)*m32 + (-10800:ℝ)*m33 + (3096:ℝ)*m34 + (1752:ℝ)*m35 + (-8784:ℝ)*m36 + (7782:ℝ)*m37 + (-37932:ℝ)*m38 + (6024:ℝ)*m39 + (-1368:ℝ)*m41 + (10440:ℝ)*m42 + (-240:ℝ)*m43 + (4128:ℝ)*m44 + (240:ℝ)*m45 + (8784:ℝ)*m46 + (-2664:ℝ)*m47 + (-2064:ℝ)*m48 + (-5040:ℝ)*m49 + (3816:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c4 : ((-27:ℝ)*v 0 + (67:ℝ)*v 4) = 0 := by
    have vanishes : (144:ℝ)*(((-27:ℝ)*v 0 + (67:ℝ)*v 4)*v 0*v 4) = 0 := by
      linear_combination (-126:ℝ)*m0 + (-5158:ℝ)*m1 + (-184:ℝ)*m2 + (-9918:ℝ)*m3 + (33462:ℝ)*m4 + (184:ℝ)*m5 + (-8912:ℝ)*m6 + (32882:ℝ)*m7 + (-20547:ℝ)*m8 + (-16828:ℝ)*m9 + (28371:ℝ)*m10 + (-51374:ℝ)*m11 + (27225:ℝ)*m12 + (-7384:ℝ)*m13 + (-11425:ℝ)*m14 + (-7847:ℝ)*m15 + (21284:ℝ)*m16 + (-41491:ℝ)*m17 + (-12662:ℝ)*m18 + (30049:ℝ)*m19 + (-11898:ℝ)*m20 + (3675:ℝ)*m21 + (-371:ℝ)*m22 + (-2600:ℝ)*m23 + (-14832:ℝ)*m24 + (14128:ℝ)*m25 + (4578:ℝ)*m26 + (-24705:ℝ)*m27 + (60624:ℝ)*m28 + (-19452:ℝ)*m29 + (4725:ℝ)*m30 + (-15480:ℝ)*m31 + (-468:ℝ)*m32 + (-6804:ℝ)*m33 + (648:ℝ)*m34 + (1956:ℝ)*m35 + (-2736:ℝ)*m36 + (2358:ℝ)*m37 + (-13212:ℝ)*m38 + (3168:ℝ)*m39 + (-1296:ℝ)*m41 + (6336:ℝ)*m42 + (1296:ℝ)*m43 + (864:ℝ)*m44 + (-1296:ℝ)*m45 + (2736:ℝ)*m46 + (-2016:ℝ)*m47 + (-432:ℝ)*m48 + (-1728:ℝ)*m49 + (1584:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (67:ℝ)*v 5) = 0 := by
    have vanishes : (192:ℝ)*(((-4:ℝ)*v 0 + (67:ℝ)*v 5)*v 0*v 4) = 0 := by
      linear_combination (258:ℝ)*m0 + (-17974:ℝ)*m1 + (-1780:ℝ)*m2 + (-39762:ℝ)*m3 + (120078:ℝ)*m4 + (1780:ℝ)*m5 + (-23432:ℝ)*m6 + (111758:ℝ)*m7 + (-73761:ℝ)*m8 + (-55144:ℝ)*m9 + (94533:ℝ)*m10 + (-175274:ℝ)*m11 + (101091:ℝ)*m12 + (-37000:ℝ)*m13 + (-33607:ℝ)*m14 + (-27125:ℝ)*m15 + (74900:ℝ)*m16 + (-140041:ℝ)*m17 + (-42362:ℝ)*m18 + (101983:ℝ)*m19 + (-41106:ℝ)*m20 + (17265:ℝ)*m21 + (-7727:ℝ)*m22 + (-8006:ℝ)*m23 + (-51408:ℝ)*m24 + (49876:ℝ)*m25 + (25332:ℝ)*m26 + (-91377:ℝ)*m27 + (211248:ℝ)*m28 + (-68748:ℝ)*m29 + (17259:ℝ)*m30 + (-54216:ℝ)*m31 + (-14088:ℝ)*m32 + (-20640:ℝ)*m33 + (2808:ℝ)*m34 + (3384:ℝ)*m35 + (-11856:ℝ)*m36 + (6198:ℝ)*m37 + (-39564:ℝ)*m38 + (8904:ℝ)*m39 + (-792:ℝ)*m41 + (9768:ℝ)*m42 + (-816:ℝ)*m43 + (3744:ℝ)*m44 + (816:ℝ)*m45 + (11856:ℝ)*m46 + (-3912:ℝ)*m47 + (-1872:ℝ)*m48 + (-4272:ℝ)*m49 + (5256:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram609
#print axioms Erdos132.NineIntegralGram609.spectrum
