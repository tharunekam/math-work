import NineGramPencil

namespace Erdos132.NineIntegralGram416
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 416. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x924aa2b14ac54e26eb063560688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-13:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 3-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 0-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 4-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 5-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 5-v 2) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 5-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 5-v 5) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 5-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 5-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 0-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 5-v 5) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 5-v 2) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 5-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 4-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 5-v 5) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 5-v 2) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 5-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 5-v 5) (v 1+v 0-v 3) (v 1+v 4-v 3) (v 1+v 5-v 2) (v 2+v 0-v 4) (v 2+v 4-v 5) (v 2+v 5-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 4-v 3) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 4-v 5) (v 2+v 2-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 5) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 5-v 2) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 5-v 4) (v 2+v 2-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 5-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 5-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 2-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 0-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 5-v 2) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 5-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 5) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 4-v 3) (v 2+v 1-v 3) (v 2+v 0-v 3) (v 2+v 4-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 5-v 2) (v 2+v 1-v 3) (v 2+v 0-v 3) (v 2+v 5-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 2+v 1-v 3) (v 2+v 0-v 3) (v 2+v 2-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m34 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 3) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 1+v 2-v 5) (v 2+v 1-v 3) (v 2+v 4-v 5) (v 2+v 2-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 3) (v 0+v 5-v 5) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 5-v 2) (v 1+v 2-v 5) (v 2+v 1-v 3) (v 2+v 5-v 4) (v 2+v 2-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 1) (v 0+v 5-v 5) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 1+v 5-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 5-v 4)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 1+v 2-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 4) (v 0+v 0-v 0) (v 0+v 4-v 3) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 2+v 4-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 4) (v 0+v 0-v 0) (v 0+v 5-v 5) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 1+v 5-v 2) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 2+v 5-v 4)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 4) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 2+v 2-v 2)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 4) (v 0+v 4-v 3) (v 0+v 5-v 5) (v 1+v 2-v 3) (v 1+v 4-v 3) (v 1+v 5-v 2) (v 2+v 2-v 8) (v 2+v 4-v 5) (v 2+v 5-v 4)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 2-v 4) (v 0+v 4-v 3) (v 0+v 2-v 3) (v 1+v 2-v 3) (v 1+v 4-v 3) (v 1+v 2-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5) (v 2+v 2-v 2)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 1) (v 0+v 0-v 0) (v 0+v 4-v 3) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 1+v 4-v 3) (v 2+v 3-v 0) (v 2+v 0-v 3) (v 2+v 4-v 5)=0 at m45
  unfold cofactor at m45
  have m47 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 4-v 5)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 0-v 8)=0 at m48
  simp only [cofactor,zero] at m48
  have m50 := minor real 1 3 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 0+v 0-v 8)=0 at m50
  simp only [cofactor,zero] at m50
  have c1 : ((-13:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (168:ℝ)*(((-13:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (4487:ℝ)*m0 + (-3880:ℝ)*m1 + (-904:ℝ)*m2 + (-801:ℝ)*m3 + (4389:ℝ)*m4 + (-4782:ℝ)*m5 + (-5488:ℝ)*m6 + (8117:ℝ)*m7 + (-2035:ℝ)*m8 + (3936:ℝ)*m9 + (-857:ℝ)*m10 + (-3543:ℝ)*m11 + (-1998:ℝ)*m12 + (-2930:ℝ)*m13 + (76:ℝ)*m14 + (-3427:ℝ)*m15 + (-187:ℝ)*m16 + (4263:ℝ)*m17 + (-6051:ℝ)*m18 + (-4119:ℝ)*m19 + (1932:ℝ)*m20 + (42:ℝ)*m21 + (361:ℝ)*m22 + (-4257:ℝ)*m23 + (-2138:ℝ)*m24 + (327:ℝ)*m25 + (-1698:ℝ)*m26 + (777:ℝ)*m27 + (2138:ℝ)*m28 + (3153:ℝ)*m29 + (4365:ℝ)*m30 + (749:ℝ)*m31 + (-5280:ℝ)*m32 + (-3480:ℝ)*m34 + (-3480:ℝ)*m35 + (2915:ℝ)*m36 + (2734:ℝ)*m37 + (2473:ℝ)*m38 + (735:ℝ)*m39 + (-650:ℝ)*m40 + (-3895:ℝ)*m41 + (-2814:ℝ)*m42 + (3480:ℝ)*m43 + (3480:ℝ)*m44 + (3230:ℝ)*m45 + (-448:ℝ)*m47 + (-168:ℝ)*m48 + (-546:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (168:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (840:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (6685:ℝ)*m0 + (-5018:ℝ)*m1 + (-668:ℝ)*m2 + (-1899:ℝ)*m3 + (6069:ℝ)*m4 + (-5064:ℝ)*m5 + (-5390:ℝ)*m6 + (11065:ℝ)*m7 + (-1247:ℝ)*m8 + (4668:ℝ)*m9 + (-1549:ℝ)*m10 + (-3783:ℝ)*m11 + (-2214:ℝ)*m12 + (-2896:ℝ)*m13 + (200:ℝ)*m14 + (-2861:ℝ)*m15 + (1189:ℝ)*m16 + (6573:ℝ)*m17 + (-8493:ℝ)*m18 + (-5259:ℝ)*m19 + (3234:ℝ)*m20 + (210:ℝ)*m21 + (-1507:ℝ)*m22 + (-5085:ℝ)*m23 + (-2284:ℝ)*m24 + (393:ℝ)*m25 + (-768:ℝ)*m26 + (1239:ℝ)*m27 + (2284:ℝ)*m28 + (3453:ℝ)*m29 + (3519:ℝ)*m30 + (2737:ℝ)*m31 + (-5340:ℝ)*m32 + (-3846:ℝ)*m34 + (-3846:ℝ)*m35 + (2767:ℝ)*m36 + (3176:ℝ)*m37 + (2141:ℝ)*m38 + (1029:ℝ)*m39 + (836:ℝ)*m40 + (-4769:ℝ)*m41 + (-4998:ℝ)*m42 + (3846:ℝ)*m43 + (3846:ℝ)*m44 + (4342:ℝ)*m45 + (-980:ℝ)*m47 + (-840:ℝ)*m48 + (1050:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (840:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (420:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-805:ℝ)*m0 + (143:ℝ)*m1 + (1958:ℝ)*m2 + (-2421:ℝ)*m3 + (-714:ℝ)*m4 + (2049:ℝ)*m5 + (1505:ℝ)*m6 + (260:ℝ)*m7 + (-388:ℝ)*m8 + (-1788:ℝ)*m9 + (-2666:ℝ)*m10 + (-2382:ℝ)*m11 + (1674:ℝ)*m12 + (391:ℝ)*m13 + (670:ℝ)*m14 + (461:ℝ)*m15 + (326:ℝ)*m16 + (-2163:ℝ)*m17 + (-867:ℝ)*m18 + (-636:ℝ)*m19 + (231:ℝ)*m20 + (2310:ℝ)*m21 + (-1448:ℝ)*m22 + (1440:ℝ)*m23 + (-1301:ℝ)*m24 + (-2643:ℝ)*m25 + (-267:ℝ)*m26 + (21:ℝ)*m27 + (1301:ℝ)*m28 + (1182:ℝ)*m29 + (-2169:ℝ)*m30 + (-2842:ℝ)*m31 + (1200:ℝ)*m32 + (1461:ℝ)*m34 + (1461:ℝ)*m35 + (188:ℝ)*m36 + (-1721:ℝ)*m37 + (-416:ℝ)*m38 + (-2289:ℝ)*m39 + (1969:ℝ)*m40 + (-601:ℝ)*m41 + (588:ℝ)*m42 + (-1461:ℝ)*m43 + (-1461:ℝ)*m44 + (1448:ℝ)*m45 + (-70:ℝ)*m47 + (210:ℝ)*m48 + (210:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (420:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (210:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-1610:ℝ)*m0 + (1636:ℝ)*m1 + (811:ℝ)*m2 + (963:ℝ)*m3 + (-2373:ℝ)*m4 + (1938:ℝ)*m5 + (1120:ℝ)*m6 + (-2180:ℝ)*m7 + (709:ℝ)*m8 + (-1146:ℝ)*m9 + (473:ℝ)*m10 + (636:ℝ)*m11 + (1593:ℝ)*m12 + (647:ℝ)*m13 + (-820:ℝ)*m14 + (-158:ℝ)*m15 + (247:ℝ)*m16 + (-546:ℝ)*m17 + (3126:ℝ)*m18 + (1698:ℝ)*m19 + (-1428:ℝ)*m20 + (-105:ℝ)*m21 + (-871:ℝ)*m22 + (1665:ℝ)*m23 + (1313:ℝ)*m24 + (-1101:ℝ)*m25 + (276:ℝ)*m26 + (42:ℝ)*m27 + (-1313:ℝ)*m28 + (-606:ℝ)*m29 + (-1368:ℝ)*m30 + (-959:ℝ)*m31 + (915:ℝ)*m32 + (1707:ℝ)*m34 + (1707:ℝ)*m35 + (-704:ℝ)*m36 + (-1417:ℝ)*m37 + (-292:ℝ)*m38 + (147:ℝ)*m39 + (428:ℝ)*m40 + (1768:ℝ)*m41 + (231:ℝ)*m42 + (-1707:ℝ)*m43 + (-1707:ℝ)*m44 + (-74:ℝ)*m45 + (-140:ℝ)*m47 + (420:ℝ)*m48 + (420:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (210:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (210:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-35:ℝ)*m0 + (232:ℝ)*m1 + (172:ℝ)*m2 + (-324:ℝ)*m3 + (-231:ℝ)*m4 + (291:ℝ)*m5 + (490:ℝ)*m6 + (-65:ℝ)*m7 + (223:ℝ)*m8 + (-372:ℝ)*m9 + (-184:ℝ)*m10 + (-3:ℝ)*m11 + (306:ℝ)*m12 + (359:ℝ)*m13 + (-10:ℝ)*m14 + (184:ℝ)*m15 + (139:ℝ)*m16 + (-42:ℝ)*m17 + (12:ℝ)*m18 + (96:ℝ)*m19 + (84:ℝ)*m20 + (210:ℝ)*m21 + (-457:ℝ)*m22 + (270:ℝ)*m23 + (26:ℝ)*m24 + (-237:ℝ)*m25 + (177:ℝ)*m26 + (-21:ℝ)*m27 + (-26:ℝ)*m28 + (-12:ℝ)*m29 + (-576:ℝ)*m30 + (-203:ℝ)*m31 + (330:ℝ)*m32 + (249:ℝ)*m34 + (249:ℝ)*m35 + (-173:ℝ)*m36 + (-184:ℝ)*m37 + (-274:ℝ)*m38 + (-231:ℝ)*m39 + (311:ℝ)*m40 + (166:ℝ)*m41 + (42:ℝ)*m42 + (-249:ℝ)*m43 + (-249:ℝ)*m44 + (142:ℝ)*m45 + (-140:ℝ)*m47 + (105:ℝ)*m48 + (105:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (210:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram416
#print axioms Erdos132.NineIntegralGram416.spectrum
