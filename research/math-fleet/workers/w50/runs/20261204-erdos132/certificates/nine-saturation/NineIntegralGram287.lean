import NineGramPencil

namespace Erdos132.NineIntegralGram287
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 287. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d44b74b54a3586a9802713088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (13:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (13:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (13:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (13:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 0) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 2+v 0-v 0) (v 2+v 1-v 3) (v 2+v 0-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 2+v 0-v 0) (v 2+v 1-v 3) (v 2+v 3-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 0) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 1) (v 2+v 0-v 0) (v 2+v 1-v 3) (v 2+v 4-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 0) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 0-v 0) (v 2+v 0-v 0) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 2+v 0-v 0) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 2-v 5) (v 2+v 0-v 0) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 4-v 1) (v 2+v 0-v 0) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 0) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 3-v 3) (v 2+v 0-v 0) (v 2+v 0-v 1) (v 2+v 3-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 2-v 5) (v 2+v 0-v 0) (v 2+v 0-v 1) (v 2+v 2-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 4-v 1) (v 2+v 0-v 0) (v 2+v 0-v 1) (v 2+v 4-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 2+v 0-v 0) (v 2+v 0-v 1) (v 2+v 3-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 2-v 5) (v 2+v 0-v 0) (v 2+v 3-v 5) (v 2+v 2-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 2+v 0-v 0) (v 2+v 3-v 5) (v 2+v 4-v 3)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 3-v 2) (v 2+v 0-v 0) (v 2+v 3-v 5) (v 2+v 3-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 4-v 1) (v 2+v 0-v 0) (v 2+v 2-v 2) (v 2+v 4-v 3)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 0) (v 2+v 2-v 2) (v 2+v 3-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 4-v 1) (v 1+v 3-v 2) (v 2+v 0-v 0) (v 2+v 4-v 3) (v 2+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 0) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 0) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 0) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 0) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 0) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 1+v 3-v 3) (v 2+v 1-v 3) (v 2+v 0-v 1) (v 2+v 3-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 1+v 2-v 5) (v 2+v 1-v 3) (v 2+v 0-v 1) (v 2+v 2-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 1+v 4-v 1) (v 2+v 1-v 3) (v 2+v 0-v 1) (v 2+v 4-v 3)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 0-v 1) (v 2+v 3-v 1)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 2-v 5) (v 2+v 1-v 3) (v 2+v 3-v 5) (v 2+v 2-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 2+v 1-v 3) (v 2+v 3-v 5) (v 2+v 4-v 3)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 3-v 5) (v 2+v 3-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 1) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 4-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 3-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 4-v 1) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 4-v 3) (v 2+v 3-v 1)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 0) (v 0+v 3-v 4) (v 0+v 2-v 1) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 1+v 2-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 2-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 0) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 4-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 0) (v 0+v 2-v 1) (v 0+v 4-v 5) (v 1+v 2-v 3) (v 1+v 2-v 5) (v 1+v 4-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 4-v 3)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 0-v 0) (v 0+v 3-v 4) (v 0+v 2-v 1) (v 1+v 0-v 0) (v 1+v 3-v 3) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 3-v 5) (v 2+v 2-v 2)=0 at m38
  unfold cofactor at m38
  have m39 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 0-v 0) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 2+v 0-v 1) (v 2+v 3-v 5) (v 2+v 4-v 3)=0 at m39
  unfold cofactor at m39
  have m41 := minor real 1 2 3 5 7 8
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 5) (v 0+v 3-v 2) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 1+v 3-v 2) (v 2+v 3-v 5) (v 2+v 4-v 3) (v 2+v 3-v 1)=0 at m41
  unfold cofactor at m41
  have m42 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 0-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 3-v 5)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 2-v 3)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 0-v 0) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 0-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 3-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 5)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 2-v 5) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 3)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 4-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 4-v 3)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 2 4 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 0+v 1-v 0) (v 0+v 3-v 5) (v 0+v 4-v 3)=0 at m49
  simp only [cofactor,zero] at m49
  have m53 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 5) (v 3+v 0-v 4) (v 3+v 0-v 5) (v 3+v 3-v 8)=0 at m53
  simp only [cofactor,zero] at m53
  have c1 : ((-3:ℝ)*v 0 + (13:ℝ)*v 1) = 0 := by
    have vanishes : (5724:ℝ)*(((-3:ℝ)*v 0 + (13:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-9287:ℝ)*m0 + (-328421:ℝ)*m1 + (223591:ℝ)*m2 + (110006:ℝ)*m3 + (77693:ℝ)*m4 + (2967:ℝ)*m5 + (-195865:ℝ)*m6 + (31453:ℝ)*m7 + (399981:ℝ)*m8 + (49166:ℝ)*m9 + (-47913:ℝ)*m10 + (-112479:ℝ)*m11 + (-254724:ℝ)*m12 + (-163233:ℝ)*m13 + (272611:ℝ)*m14 + (-47223:ℝ)*m15 + (25758:ℝ)*m16 + (13897:ℝ)*m17 + (101601:ℝ)*m18 + (53196:ℝ)*m19 + (-75907:ℝ)*m20 + (-80854:ℝ)*m21 + (118733:ℝ)*m22 + (139966:ℝ)*m23 + (-84157:ℝ)*m24 + (107232:ℝ)*m25 + (329613:ℝ)*m26 + (149400:ℝ)*m27 + (-234578:ℝ)*m28 + (31482:ℝ)*m29 + (-55809:ℝ)*m30 + (52715:ℝ)*m31 + (-87291:ℝ)*m32 + (178139:ℝ)*m33 + (93982:ℝ)*m34 + (15741:ℝ)*m35 + (-55809:ℝ)*m36 + (-55809:ℝ)*m37 + (60102:ℝ)*m38 + (-2862:ℝ)*m39 + (31482:ℝ)*m41 + (7155:ℝ)*m42 + (-20034:ℝ)*m43 + (53424:ℝ)*m44 + (19080:ℝ)*m45 + (19080:ℝ)*m46 + (-16218:ℝ)*m47 + (-16218:ℝ)*m48 + (28620:ℝ)*m49 + (14310:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (5724:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (13:ℝ)*v 2) = 0 := by
    have vanishes : (5724:ℝ)*(((-4:ℝ)*v 0 + (13:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-31393:ℝ)*m0 + (235631:ℝ)*m1 + (-126463:ℝ)*m2 + (-59930:ℝ)*m3 + (-58073:ℝ)*m4 + (-17169:ℝ)*m5 + (72223:ℝ)*m6 + (-13057:ℝ)*m7 + (-261525:ℝ)*m8 + (-51038:ℝ)*m9 + (27987:ℝ)*m10 + (48057:ℝ)*m11 + (189546:ℝ)*m12 + (105237:ℝ)*m13 + (-120565:ℝ)*m14 + (30051:ℝ)*m15 + (-2862:ℝ)*m16 + (-14131:ℝ)*m17 + (-44361:ℝ)*m18 + (-31434:ℝ)*m19 + (38935:ℝ)*m20 + (74446:ℝ)*m21 + (-69575:ℝ)*m22 + (-78154:ℝ)*m23 + (59551:ℝ)*m24 + (-57120:ℝ)*m25 + (-215781:ℝ)*m26 + (-88542:ℝ)*m27 + (152534:ℝ)*m28 + (-20034:ℝ)*m29 + (18603:ℝ)*m30 + (-28613:ℝ)*m31 + (38637:ℝ)*m32 + (-119639:ℝ)*m33 + (-60088:ℝ)*m34 + (-10017:ℝ)*m35 + (18603:ℝ)*m36 + (18603:ℝ)*m37 + (-31482:ℝ)*m38 + (8586:ℝ)*m39 + (-20034:ℝ)*m41 + (15741:ℝ)*m42 + (-14310:ℝ)*m43 + (-36252:ℝ)*m44 + (-7632:ℝ)*m45 + (-7632:ℝ)*m46 + (-954:ℝ)*m47 + (-954:ℝ)*m48 + (-11448:ℝ)*m49 + (-5724:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (5724:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (13:ℝ)*v 3) = 0 := by
    have vanishes : (318:ℝ)*(((-7:ℝ)*v 0 + (13:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-1363:ℝ)*m0 + (-5961:ℝ)*m1 + (5903:ℝ)*m2 + (2704:ℝ)*m3 + (1636:ℝ)*m4 + (-542:ℝ)*m5 + (-4971:ℝ)*m6 + (1295:ℝ)*m7 + (8784:ℝ)*m8 + (208:ℝ)*m9 + (-1549:ℝ)*m10 + (-3813:ℝ)*m11 + (-4206:ℝ)*m12 + (-3573:ℝ)*m13 + (8811:ℝ)*m14 + (-954:ℝ)*m15 + (1272:ℝ)*m16 + (26:ℝ)*m17 + (3180:ℝ)*m18 + (1716:ℝ)*m19 + (-2093:ℝ)*m20 + (-1461:ℝ)*m21 + (2965:ℝ)*m22 + (3785:ℝ)*m23 + (-1718:ℝ)*m24 + (3018:ℝ)*m25 + (6909:ℝ)*m26 + (3732:ℝ)*m27 + (-5247:ℝ)*m28 + (636:ℝ)*m29 + (-2067:ℝ)*m30 + (1456:ℝ)*m31 + (-2703:ℝ)*m32 + (3835:ℝ)*m33 + (2117:ℝ)*m34 + (318:ℝ)*m35 + (-2067:ℝ)*m36 + (-2067:ℝ)*m37 + (1590:ℝ)*m38 + (318:ℝ)*m39 + (636:ℝ)*m41 + (583:ℝ)*m42 + (-1908:ℝ)*m43 + (954:ℝ)*m44 + (-742:ℝ)*m45 + (636:ℝ)*m46 + (-954:ℝ)*m47 + (-954:ℝ)*m48 + (954:ℝ)*m49 + (477:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (318:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (13:ℝ)*v 4) = 0 := by
    have vanishes : (106:ℝ)*(((-9:ℝ)*v 0 + (13:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-1002:ℝ)*m0 + (504:ℝ)*m1 + (1579:ℝ)*m2 + (442:ℝ)*m3 + (1093:ℝ)*m4 + (-1276:ℝ)*m5 + (-2240:ℝ)*m6 + (997:ℝ)*m7 + (1497:ℝ)*m8 + (-390:ℝ)*m9 + (-428:ℝ)*m10 + (-635:ℝ)*m11 + (-289:ℝ)*m12 + (-820:ℝ)*m13 + (3414:ℝ)*m14 + (477:ℝ)*m15 + (742:ℝ)*m16 + (-221:ℝ)*m17 + (477:ℝ)*m18 + (1261:ℝ)*m19 + (-468:ℝ)*m20 + (-381:ℝ)*m21 + (370:ℝ)*m22 + (714:ℝ)*m23 + (-25:ℝ)*m24 + (688:ℝ)*m25 + (660:ℝ)*m26 + (1085:ℝ)*m27 + (-1166:ℝ)*m28 + (-318:ℝ)*m29 + (-689:ℝ)*m30 + (26:ℝ)*m31 + (-371:ℝ)*m32 + (130:ℝ)*m33 + (105:ℝ)*m34 + (-159:ℝ)*m35 + (-689:ℝ)*m36 + (-689:ℝ)*m37 + (-106:ℝ)*m38 + (530:ℝ)*m39 + (-318:ℝ)*m41 + (53:ℝ)*m42 + (-424:ℝ)*m43 + (212:ℝ)*m44 + (-318:ℝ)*m45 + (-318:ℝ)*m46 + (-212:ℝ)*m47 + (-212:ℝ)*m48 + (212:ℝ)*m49 + (106:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (106:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
    have vanishes : (318:ℝ)*(((-1:ℝ)*v 0 + (13:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (-581:ℝ)*m0 + (-23765:ℝ)*m1 + (18800:ℝ)*m2 + (6929:ℝ)*m3 + (7783:ℝ)*m4 + (-733:ℝ)*m5 + (-13881:ℝ)*m6 + (3812:ℝ)*m7 + (30035:ℝ)*m8 + (3289:ℝ)*m9 + (-4125:ℝ)*m10 + (-9264:ℝ)*m11 + (-20086:ℝ)*m12 + (-11670:ℝ)*m13 + (20859:ℝ)*m14 + (-1908:ℝ)*m15 + (2544:ℝ)*m16 + (-364:ℝ)*m17 + (6360:ℝ)*m18 + (5603:ℝ)*m19 + (-5837:ℝ)*m20 + (-7212:ℝ)*m21 + (8946:ℝ)*m22 + (10716:ℝ)*m23 + (-6582:ℝ)*m24 + (7674:ℝ)*m25 + (24114:ℝ)*m26 + (11988:ℝ)*m27 + (-18073:ℝ)*m28 + (1272:ℝ)*m29 + (-4134:ℝ)*m30 + (3042:ℝ)*m31 + (-5406:ℝ)*m32 + (13143:ℝ)*m33 + (6561:ℝ)*m34 + (636:ℝ)*m35 + (-4134:ℝ)*m36 + (-4134:ℝ)*m37 + (3180:ℝ)*m38 + (636:ℝ)*m39 + (1272:ℝ)*m41 + (1166:ℝ)*m42 + (-3816:ℝ)*m43 + (3286:ℝ)*m44 + (1272:ℝ)*m45 + (1272:ℝ)*m46 + (-530:ℝ)*m47 + (-1908:ℝ)*m48 + (1908:ℝ)*m49 + (954:ℝ)*m53
    by_contra bad
    exact (mul_ne_zero (by norm_num : (318:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram287
#print axioms Erdos132.NineIntegralGram287.spectrum
