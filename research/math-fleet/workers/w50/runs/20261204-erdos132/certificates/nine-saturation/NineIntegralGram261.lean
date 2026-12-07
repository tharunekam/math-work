import NineGramPencil

namespace Erdos132.NineIntegralGram261
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 261. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x11b9658d41180ab66815c4d8088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-13:ℝ)*v 0 + (7:ℝ)*v 1) = 0 ∧
    ((-9:ℝ)*v 0 + (7:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (7:ℝ)*v 3) = 0 ∧
    ((-4:ℝ)*v 0 + (7:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 0-v 3)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 0-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 0)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 5) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 0-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 2+v 0-v 3) (v 2+v 0-v 3) (v 2+v 0-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 0-v 3) (v 2+v 3-v 0)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 0-v 3) (v 2+v 3-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 0-v 3) (v 2+v 2-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 0-v 4) (v 2+v 3-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 0-v 5) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 0-v 4) (v 2+v 3-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 0-v 4) (v 2+v 2-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 3-v 4) (v 2+v 2-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 0-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 2+v 1-v 3) (v 2+v 0-v 3) (v 2+v 0-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 0-v 3) (v 2+v 3-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 2+v 1-v 3) (v 2+v 0-v 3) (v 2+v 3-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 2+v 1-v 3) (v 2+v 0-v 3) (v 2+v 2-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 0-v 4) (v 2+v 3-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 3-v 0) (v 2+v 1-v 3) (v 2+v 0-v 4) (v 2+v 3-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 2+v 1-v 3) (v 2+v 0-v 4) (v 2+v 2-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 0) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 0) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 3) (v 0+v 0-v 5) (v 0+v 0-v 0) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 2+v 0-v 4)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 3) (v 0+v 0-v 5) (v 0+v 3-v 0) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 2+v 3-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 3) (v 0+v 0-v 5) (v 0+v 3-v 5) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 2+v 3-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 3) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 2+v 2-v 2)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 2-v 3) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 0-v 4) (v 2+v 3-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 3) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 2-v 3) (v 1+v 0-v 5) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 0-v 4) (v 2+v 3-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 3) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 2-v 3) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 0-v 4) (v 2+v 2-v 2)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 0) (v 0+v 3-v 5) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 0-v 5) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 0-v 4) (v 2+v 3-v 0)=0 at m43
  unfold cofactor at m43
  have m45 := minor real 1 2 3 4 5 8
  change cofactor (v 0+v 0-v 5) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 0-v 4) (v 2+v 2-v 2)=0 at m45
  unfold cofactor at m45
  have m46 := minor real 1 2 3 5 6 7
  change cofactor (v 0+v 0-v 0) (v 0+v 3-v 0) (v 0+v 3-v 5) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m46
  unfold cofactor at m46
  have m47 := minor real 1 2 3 5 7 8
  change cofactor (v 0+v 0-v 0) (v 0+v 3-v 5) (v 0+v 2-v 1) (v 1+v 0-v 5) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 3-v 4) (v 2+v 2-v 2)=0 at m47
  unfold cofactor at m47
  have m50 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 0+v 0-v 5) (v 0+v 1-v 3) (v 0+v 3-v 4)=0 at m50
  simp only [cofactor,zero] at m50
  have m52 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 3) (v 0+v 0-v 5) (v 0+v 2-v 3) (v 0+v 0-v 8)=0 at m52
  simp only [cofactor,zero] at m52
  have m53 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 4) (v 0+v 0-v 5) (v 0+v 2-v 3) (v 0+v 0-v 3)=0 at m53
  simp only [cofactor,zero] at m53
  have c1 : ((-13:ℝ)*v 0 + (7:ℝ)*v 1) = 0 := by
    have vanishes : (1296:ℝ)*(((-13:ℝ)*v 0 + (7:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (1364:ℝ)*m0 + (-10200:ℝ)*m1 + (18092:ℝ)*m2 + (6976:ℝ)*m3 + (-14432:ℝ)*m4 + (10488:ℝ)*m5 + (1686:ℝ)*m6 + (-14771:ℝ)*m7 + (-5250:ℝ)*m8 + (9708:ℝ)*m9 + (4323:ℝ)*m10 + (-1662:ℝ)*m11 + (-3875:ℝ)*m12 + (1362:ℝ)*m13 + (-14610:ℝ)*m14 + (7046:ℝ)*m15 + (-9048:ℝ)*m16 + (-3396:ℝ)*m17 + (5985:ℝ)*m18 + (-588:ℝ)*m19 + (5180:ℝ)*m20 + (2774:ℝ)*m21 + (-11094:ℝ)*m22 + (-4013:ℝ)*m23 + (6312:ℝ)*m24 + (-1931:ℝ)*m25 + (8748:ℝ)*m26 + (14421:ℝ)*m27 + (-21155:ℝ)*m28 + (27590:ℝ)*m29 + (-14340:ℝ)*m30 + (8748:ℝ)*m31 + (-15280:ℝ)*m32 + (-10647:ℝ)*m33 + (109:ℝ)*m34 + (-22317:ℝ)*m35 + (-6436:ℝ)*m36 + (10721:ℝ)*m37 + (1227:ℝ)*m38 + (3110:ℝ)*m39 + (570:ℝ)*m40 + (1274:ℝ)*m41 + (5458:ℝ)*m42 + (5264:ℝ)*m43 + (18798:ℝ)*m45 + (2122:ℝ)*m46 + (-8316:ℝ)*m47 + (-3660:ℝ)*m50 + (-1944:ℝ)*m52 + (-9072:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1296:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-9:ℝ)*v 0 + (7:ℝ)*v 2) = 0 := by
    have vanishes : (2592:ℝ)*(((-9:ℝ)*v 0 + (7:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-962:ℝ)*m0 + (2496:ℝ)*m1 + (-1472:ℝ)*m2 + (-394:ℝ)*m3 + (5984:ℝ)*m4 + (132:ℝ)*m5 + (3210:ℝ)*m6 + (-12379:ℝ)*m7 + (11046:ℝ)*m8 + (-12876:ℝ)*m9 + (789:ℝ)*m10 + (6774:ℝ)*m11 + (7415:ℝ)*m12 + (-7590:ℝ)*m13 + (10686:ℝ)*m14 + (-8822:ℝ)*m15 + (3936:ℝ)*m16 + (-528:ℝ)*m17 + (-6741:ℝ)*m18 + (9786:ℝ)*m19 + (-11312:ℝ)*m20 + (4234:ℝ)*m21 + (-9174:ℝ)*m22 + (-6523:ℝ)*m23 + (-552:ℝ)*m24 + (3419:ℝ)*m25 + (-4752:ℝ)*m26 + (2733:ℝ)*m27 + (-1333:ℝ)*m28 + (4132:ℝ)*m29 + (3180:ℝ)*m30 + (-4752:ℝ)*m31 + (-2552:ℝ)*m32 + (4599:ℝ)*m33 + (-4867:ℝ)*m34 + (-2271:ℝ)*m35 + (-254:ℝ)*m36 + (8923:ℝ)*m37 + (-12909:ℝ)*m38 + (6040:ℝ)*m39 + (-4422:ℝ)*m40 + (12250:ℝ)*m41 + (6182:ℝ)*m42 + (7000:ℝ)*m43 + (-7278:ℝ)*m45 + (-4162:ℝ)*m46 + (5292:ℝ)*m47 + (-4512:ℝ)*m50 + (-1296:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2592:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (7:ℝ)*v 3) = 0 := by
    have vanishes : (432:ℝ)*(((-1:ℝ)*v 0 + (7:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (194:ℝ)*m0 + (96:ℝ)*m1 + (344:ℝ)*m2 + (-62:ℝ)*m3 + (-248:ℝ)*m4 + (-276:ℝ)*m5 + (894:ℝ)*m6 + (-569:ℝ)*m7 + (42:ℝ)*m8 + (348:ℝ)*m9 + (-321:ℝ)*m10 + (-6:ℝ)*m11 + (13:ℝ)*m12 + (246:ℝ)*m13 + (474:ℝ)*m14 + (134:ℝ)*m15 + (-120:ℝ)*m16 + (-408:ℝ)*m17 + (-63:ℝ)*m18 + (-210:ℝ)*m19 + (392:ℝ)*m20 + (-682:ℝ)*m21 + (30:ℝ)*m22 + (199:ℝ)*m23 + (192:ℝ)*m24 + (121:ℝ)*m25 + (360:ℝ)*m26 + (-33:ℝ)*m27 + (-527:ℝ)*m28 + (-652:ℝ)*m29 + (-372:ℝ)*m30 + (360:ℝ)*m31 + (128:ℝ)*m32 + (-315:ℝ)*m33 + (127:ℝ)*m34 + (75:ℝ)*m35 + (-370:ℝ)*m36 + (281:ℝ)*m37 + (-87:ℝ)*m38 + (536:ℝ)*m39 + (-330:ℝ)*m40 + (14:ℝ)*m41 + (-158:ℝ)*m42 + (-280:ℝ)*m43 + (6:ℝ)*m45 + (394:ℝ)*m46 + (-252:ℝ)*m47 + (-96:ℝ)*m50 + (648:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (432:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-4:ℝ)*v 0 + (7:ℝ)*v 4) = 0 := by
    have vanishes : (2592:ℝ)*(((-4:ℝ)*v 0 + (7:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-4262:ℝ)*m0 + (23808:ℝ)*m1 + (-31952:ℝ)*m2 + (-13150:ℝ)*m3 + (36608:ℝ)*m4 + (-15780:ℝ)*m5 + (-2442:ℝ)*m6 + (9731:ℝ)*m7 + (18858:ℝ)*m8 + (-47508:ℝ)*m9 + (-3189:ℝ)*m10 + (3930:ℝ)*m11 + (13577:ℝ)*m12 + (-8922:ℝ)*m13 + (44850:ℝ)*m14 + (-20906:ℝ)*m15 + (19632:ℝ)*m16 + (8688:ℝ)*m17 + (-15435:ℝ)*m18 + (11550:ℝ)*m19 + (-34160:ℝ)*m20 + (7558:ℝ)*m21 + (2022:ℝ)*m22 + (-5941:ℝ)*m23 + (-15384:ℝ)*m24 + (9365:ℝ)*m25 + (-24624:ℝ)*m26 + (-23493:ℝ)*m27 + (36149:ℝ)*m28 + (-34268:ℝ)*m29 + (29460:ℝ)*m30 + (-24624:ℝ)*m31 + (15784:ℝ)*m32 + (21609:ℝ)*m33 + (-6661:ℝ)*m34 + (33279:ℝ)*m35 + (13366:ℝ)*m36 + (-9083:ℝ)*m37 + (-25419:ℝ)*m38 + (-1472:ℝ)*m39 + (-15690:ℝ)*m40 + (24934:ℝ)*m41 + (3866:ℝ)*m42 + (-4760:ℝ)*m43 + (-40722:ℝ)*m45 + (-10942:ℝ)*m46 + (30996:ℝ)*m47 + (-4656:ℝ)*m50 + (-2592:ℝ)*m52 + (18144:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2592:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
    have vanishes : (2592:ℝ)*(((-3:ℝ)*v 0 + (7:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (2050:ℝ)*m0 + (1056:ℝ)*m1 + (424:ℝ)*m2 + (-94:ℝ)*m3 + (1136:ℝ)*m4 + (-5556:ℝ)*m5 + (9834:ℝ)*m6 + (-13735:ℝ)*m7 + (-3570:ℝ)*m8 + (9876:ℝ)*m9 + (-2523:ℝ)*m10 + (438:ℝ)*m11 + (1487:ℝ)*m12 + (2706:ℝ)*m13 + (4710:ℝ)*m14 + (-3398:ℝ)*m15 + (-1824:ℝ)*m16 + (-456:ℝ)*m17 + (-5229:ℝ)*m18 + (1974:ℝ)*m19 + (-1064:ℝ)*m20 + (-5318:ℝ)*m21 + (-174:ℝ)*m22 + (1013:ℝ)*m23 + (-3432:ℝ)*m24 + (4187:ℝ)*m25 + (4968:ℝ)*m26 + (1905:ℝ)*m27 + (-7477:ℝ)*m28 + (-6248:ℝ)*m29 + (444:ℝ)*m30 + (4968:ℝ)*m31 + (-3464:ℝ)*m32 + (1575:ℝ)*m33 + (-31:ℝ)*m34 + (-9255:ℝ)*m35 + (-10706:ℝ)*m36 + (13843:ℝ)*m37 + (-5745:ℝ)*m38 + (8836:ℝ)*m39 + (-3630:ℝ)*m40 + (7378:ℝ)*m41 + (2630:ℝ)*m42 + (-1400:ℝ)*m43 + (5106:ℝ)*m45 + (3662:ℝ)*m46 + (-6804:ℝ)*m47 + (-1560:ℝ)*m50 + (2592:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2592:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram261
#print axioms Erdos132.NineIntegralGram261.spectrum
