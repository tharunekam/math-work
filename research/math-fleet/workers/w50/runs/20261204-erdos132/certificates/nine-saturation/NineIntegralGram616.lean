import NineGramPencil

namespace Erdos132.NineIntegralGram616
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 616. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6246c56db149ae50e1a2a22c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-9:ℝ)*v 0 + (7:ℝ)*v 1) = 0 ∧
    ((-13:ℝ)*v 0 + (7:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (7:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (7:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 4-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 5-v 0)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 0-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 1-v 0) (v 2+v 1-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 4-v 4) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 5-v 3) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 5-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 0-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 4-v 5) (v 2+v 0-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 1) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 5-v 3) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 5-v 0) (v 2+v 0-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 0-v 3) (v 2+v 1-v 3)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 5) (v 2+v 1-v 0) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 0) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 4-v 4) (v 2+v 1-v 0) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 0) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 5-v 3) (v 2+v 1-v 0) (v 2+v 3-v 1) (v 2+v 5-v 0)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 0) (v 0+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 1-v 0) (v 2+v 3-v 1) (v 2+v 0-v 3)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 0) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 5) (v 0+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 1+v 0-v 5) (v 2+v 1-v 0) (v 2+v 4-v 5) (v 2+v 0-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 5-v 1) (v 0+v 0-v 4) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 1+v 0-v 5) (v 2+v 1-v 0) (v 2+v 5-v 0) (v 2+v 0-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 0-v 3) (v 2+v 1-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 3-v 0) (v 0+v 4-v 5) (v 0+v 0-v 4) (v 1+v 3-v 5) (v 1+v 4-v 4) (v 1+v 0-v 5) (v 2+v 3-v 1) (v 2+v 4-v 5) (v 2+v 0-v 3)=0 at m23
  unfold cofactor at m23
  have m24 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 3-v 0) (v 0+v 5-v 1) (v 0+v 0-v 4) (v 1+v 3-v 5) (v 1+v 5-v 3) (v 1+v 0-v 5) (v 2+v 3-v 1) (v 2+v 5-v 0) (v 2+v 0-v 3)=0 at m24
  unfold cofactor at m24
  have m25 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 0) (v 3+v 1-v 5) (v 3+v 3-v 8)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 3+v 0-v 0) (v 3+v 1-v 5) (v 3+v 4-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 3+v 0-v 0) (v 3+v 1-v 5) (v 3+v 5-v 3)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 3+v 0-v 0) (v 3+v 1-v 5) (v 3+v 0-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 0) (v 3+v 1-v 5) (v 3+v 1-v 0)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 5) (v 3+v 0-v 0) (v 3+v 2-v 1) (v 3+v 3-v 8)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 4-v 4) (v 3+v 0-v 0) (v 3+v 2-v 1) (v 3+v 4-v 3)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 5-v 3) (v 3+v 0-v 0) (v 3+v 2-v 1) (v 3+v 5-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 5) (v 3+v 0-v 0) (v 3+v 2-v 1) (v 3+v 0-v 5)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 3+v 0-v 0) (v 3+v 2-v 1) (v 3+v 1-v 0)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 4-v 4) (v 3+v 0-v 0) (v 3+v 3-v 8) (v 3+v 4-v 3)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 5-v 3) (v 3+v 0-v 0) (v 3+v 3-v 8) (v 3+v 5-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 5-v 3) (v 3+v 0-v 0) (v 3+v 4-v 3) (v 3+v 5-v 3)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 0-v 5) (v 3+v 0-v 0) (v 3+v 4-v 3) (v 3+v 0-v 5)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 1-v 1) (v 3+v 0-v 0) (v 3+v 4-v 3) (v 3+v 1-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 1) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 5-v 3) (v 1+v 0-v 5) (v 3+v 0-v 0) (v 3+v 5-v 3) (v 3+v 0-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 5-v 3) (v 1+v 1-v 1) (v 3+v 0-v 0) (v 3+v 5-v 3) (v 3+v 1-v 0)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 5) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 1+v 5-v 3) (v 3+v 1-v 5) (v 3+v 4-v 3) (v 3+v 5-v 3)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 5) (v 0+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 1+v 0-v 5) (v 3+v 1-v 5) (v 3+v 4-v 3) (v 3+v 0-v 5)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 4-v 4) (v 4+v 0-v 5) (v 4+v 2-v 5) (v 4+v 4-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m46 := minor real 1 2 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 4-v 4) (v 4+v 0-v 5) (v 4+v 3-v 3) (v 4+v 4-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 5 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 0-v 4) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 0-v 5) (v 4+v 0-v 5) (v 4+v 4-v 8) (v 4+v 0-v 3)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 2 8 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m48
  simp only [cofactor,zero] at m48
  have m50 := minor real 1 3 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5) (v 4+v 0-v 5) (v 4+v 2-v 5) (v 4+v 4-v 8)=0 at m50
  simp only [cofactor,zero] at m50
  have m53 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 5) (v 3+v 0-v 0) (v 3+v 3-v 8) (v 3+v 4-v 3) (v 4+v 0-v 5) (v 4+v 3-v 3) (v 4+v 4-v 8)=0 at m53
  simp only [cofactor,zero] at m53
  have c1 : ((-9:ℝ)*v 0 + (7:ℝ)*v 1) = 0 := by
    have vanishes : (864:ℝ)*(((-9:ℝ)*v 0 + (7:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-3163:ℝ)*m0 + (-10392:ℝ)*m1 + (-982:ℝ)*m2 + (8866:ℝ)*m3 + (7712:ℝ)*m4 + (786:ℝ)*m5 + (-3018:ℝ)*m6 + (-4632:ℝ)*m7 + (-9312:ℝ)*m8 + (-3510:ℝ)*m9 + (-5568:ℝ)*m10 + (-8058:ℝ)*m11 + (1296:ℝ)*m12 + (3132:ℝ)*m13 + (-612:ℝ)*m14 + (-988:ℝ)*m15 + (4450:ℝ)*m16 + (7414:ℝ)*m17 + (-1706:ℝ)*m18 + (7740:ℝ)*m19 + (7800:ℝ)*m20 + (-4162:ℝ)*m21 + (-4116:ℝ)*m22 + (-864:ℝ)*m23 + (-4728:ℝ)*m24 + (3468:ℝ)*m25 + (9480:ℝ)*m26 + (-9540:ℝ)*m27 + (-12660:ℝ)*m28 + (1728:ℝ)*m29 + (-3192:ℝ)*m30 + (10164:ℝ)*m31 + (240:ℝ)*m32 + (5472:ℝ)*m33 + (1164:ℝ)*m34 + (-1236:ℝ)*m35 + (1788:ℝ)*m36 + (11256:ℝ)*m37 + (432:ℝ)*m38 + (8520:ℝ)*m39 + (7056:ℝ)*m40 + (-6516:ℝ)*m41 + (-12348:ℝ)*m42 + (-7800:ℝ)*m43 + (-864:ℝ)*m44 + (864:ℝ)*m46 + (-864:ℝ)*m47 + (-432:ℝ)*m48 + (432:ℝ)*m50 + (-432:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (864:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-13:ℝ)*v 0 + (7:ℝ)*v 2) = 0 := by
    have vanishes : (4608:ℝ)*(((-13:ℝ)*v 0 + (7:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (30809:ℝ)*m0 + (63160:ℝ)*m1 + (28122:ℝ)*m2 + (-92070:ℝ)*m3 + (-114496:ℝ)*m4 + (-38846:ℝ)*m5 + (-23410:ℝ)*m6 + (-2264:ℝ)*m7 + (15200:ℝ)*m8 + (41042:ℝ)*m9 + (47104:ℝ)*m10 + (79518:ℝ)*m11 + (71136:ℝ)*m12 + (5116:ℝ)*m13 + (-59716:ℝ)*m14 + (5220:ℝ)*m15 + (-83542:ℝ)*m16 + (-30546:ℝ)*m17 + (-4546:ℝ)*m18 + (-66756:ℝ)*m19 + (-56920:ℝ)*m20 + (39318:ℝ)*m21 + (-1204:ℝ)*m22 + (22464:ℝ)*m23 + (-1784:ℝ)*m24 + (-43380:ℝ)*m25 + (42536:ℝ)*m26 + (59740:ℝ)*m27 + (28972:ℝ)*m28 + (-4608:ℝ)*m29 + (33544:ℝ)*m30 + (-60620:ℝ)*m31 + (-19456:ℝ)*m32 + (-46624:ℝ)*m33 + (-32196:ℝ)*m34 + (26284:ℝ)*m35 + (-9668:ℝ)*m36 + (-13384:ℝ)*m37 + (41184:ℝ)*m38 + (26952:ℝ)*m39 + (-51856:ℝ)*m40 + (7884:ℝ)*m41 + (93156:ℝ)*m42 + (4504:ℝ)*m43 + (22464:ℝ)*m44 + (-22464:ℝ)*m46 + (-29952:ℝ)*m47 + (-6912:ℝ)*m48 + (14976:ℝ)*m50 + (-14976:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4608:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (7:ℝ)*v 3) = 0 := by
    have vanishes : (576:ℝ)*(((-1:ℝ)*v 0 + (7:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-3523:ℝ)*m0 + (-10968:ℝ)*m1 + (-2614:ℝ)*m2 + (11794:ℝ)*m3 + (13472:ℝ)*m4 + (2754:ℝ)*m5 + (-474:ℝ)*m6 + (-312:ℝ)*m7 + (-4672:ℝ)*m8 + (-5958:ℝ)*m9 + (-7456:ℝ)*m10 + (-11786:ℝ)*m11 + (-4608:ℝ)*m12 + (92:ℝ)*m13 + (6236:ℝ)*m14 + (-1132:ℝ)*m15 + (9426:ℝ)*m16 + (5542:ℝ)*m17 + (710:ℝ)*m18 + (9244:ℝ)*m19 + (8648:ℝ)*m20 + (-5746:ℝ)*m21 + (-1876:ℝ)*m22 + (-2304:ℝ)*m23 + (-1016:ℝ)*m24 + (4908:ℝ)*m25 + (2936:ℝ)*m26 + (-10628:ℝ)*m27 + (-8420:ℝ)*m28 + (576:ℝ)*m29 + (-3416:ℝ)*m30 + (8596:ℝ)*m31 + (752:ℝ)*m32 + (6752:ℝ)*m33 + (3468:ℝ)*m34 + (-3380:ℝ)*m35 + (2332:ℝ)*m36 + (8120:ℝ)*m37 + (-2880:ℝ)*m38 + (1608:ℝ)*m39 + (5936:ℝ)*m40 + (-3348:ℝ)*m41 + (-13692:ℝ)*m42 + (-4616:ℝ)*m43 + (-2304:ℝ)*m44 + (2304:ℝ)*m46 + (1728:ℝ)*m47 + (864:ℝ)*m48 + (-864:ℝ)*m50 + (864:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (576:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (7:ℝ)*v 4) = 0 := by
    have vanishes : (20736:ℝ)*(((-3:ℝ)*v 0 + (7:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-5585:ℝ)*m0 + (-312:ℝ)*m1 + (-27722:ℝ)*m2 + (33590:ℝ)*m3 + (65728:ℝ)*m4 + (25230:ℝ)*m5 + (-13854:ℝ)*m6 + (56856:ℝ)*m7 + (28320:ℝ)*m8 + (-21570:ℝ)*m9 + (-63360:ℝ)*m10 + (-4782:ℝ)*m11 + (-80352:ℝ)*m12 + (-58524:ℝ)*m13 + (63396:ℝ)*m14 + (-31172:ℝ)*m15 + (31526:ℝ)*m16 + (-17086:ℝ)*m17 + (34610:ℝ)*m18 + (14628:ℝ)*m19 + (408:ℝ)*m20 + (7066:ℝ)*m21 + (28308:ℝ)*m22 + (5184:ℝ)*m23 + (43320:ℝ)*m24 + (4308:ℝ)*m25 + (-58728:ℝ)*m26 + (18180:ℝ)*m27 + (70836:ℝ)*m28 + (-10368:ℝ)*m29 + (23352:ℝ)*m30 + (-52500:ℝ)*m31 + (1920:ℝ)*m32 + (49824:ℝ)*m33 + (-19164:ℝ)*m34 + (33204:ℝ)*m35 + (-14172:ℝ)*m36 + (-59640:ℝ)*m37 + (-38880:ℝ)*m38 + (-56328:ℝ)*m39 + (-65520:ℝ)*m40 + (57492:ℝ)*m41 + (12348:ℝ)*m42 + (35880:ℝ)*m43 + (5184:ℝ)*m44 + (-5184:ℝ)*m46 + (41472:ℝ)*m47 + (20736:ℝ)*m48 + (-20736:ℝ)*m50 + (20736:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (20736:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
    have vanishes : (13824:ℝ)*(((-4:ℝ)*v 0 + (7:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (32617:ℝ)*m0 + (102072:ℝ)*m1 + (-6854:ℝ)*m2 + (-98950:ℝ)*m3 + (-82496:ℝ)*m4 + (5538:ℝ)*m5 + (34926:ℝ)*m6 + (29352:ℝ)*m7 + (77664:ℝ)*m8 + (43122:ℝ)*m9 + (47616:ℝ)*m10 + (71550:ℝ)*m11 + (-37152:ℝ)*m12 + (-24516:ℝ)*m13 + (-16644:ℝ)*m14 + (14500:ℝ)*m15 + (-49078:ℝ)*m16 + (-90226:ℝ)*m17 + (3998:ℝ)*m18 + (-96132:ℝ)*m19 + (-80856:ℝ)*m20 + (16630:ℝ)*m21 + (39564:ℝ)*m22 + (8640:ℝ)*m23 + (39048:ℝ)*m24 + (-6708:ℝ)*m25 + (-107736:ℝ)*m26 + (101532:ℝ)*m27 + (109548:ℝ)*m28 + (6912:ℝ)*m29 + (39816:ℝ)*m30 + (-79884:ℝ)*m31 + (10368:ℝ)*m32 + (-37920:ℝ)*m33 + (-2820:ℝ)*m34 + (23532:ℝ)*m35 + (-17796:ℝ)*m36 + (-132552:ℝ)*m37 + (-16416:ℝ)*m38 + (-78648:ℝ)*m39 + (-60816:ℝ)*m40 + (56844:ℝ)*m41 + (118692:ℝ)*m42 + (92952:ℝ)*m43 + (8640:ℝ)*m44 + (-8640:ℝ)*m46 + (20736:ℝ)*m47 + (-13824:ℝ)*m48 + (-10368:ℝ)*m50 + (10368:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (13824:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram616
#print axioms Erdos132.NineIntegralGram616.spectrum
