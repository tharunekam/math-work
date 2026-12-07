import NineGramPencil

namespace Erdos132.NineIntegralGram056
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 56. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49ba9555aacd44c4952eb31a240 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (13:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (13:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (13:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (13:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 6) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 1-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 2-v 1) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 3-v 5) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 4-v 2) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 4-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 1-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 0-v 3) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 5) (v 0+v 0-v 3) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 2) (v 0+v 0-v 3) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 0+v 1-v 2) (v 0+v 1-v 5) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 5) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 3-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 2) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 4-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 1-v 3)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 5) (v 0+v 0-v 3) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 2) (v 0+v 0-v 3) (v 0+v 2-v 1) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 4-v 2)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 0+v 2-v 1) (v 0+v 1-v 5) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 1-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 4-v 2) (v 0+v 0-v 3) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 3-v 5) (v 1+v 4-v 2)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 0-v 5) (v 1+v 3-v 5) (v 1+v 1-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 1-v 2) (v 0+v 0-v 3) (v 0+v 4-v 2) (v 0+v 1-v 5) (v 1+v 0-v 5) (v 1+v 4-v 2) (v 1+v 1-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 3-v 5) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 4-v 2) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 1-v 2) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 3-v 5) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 3)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 0-v 3) (v 0+v 2-v 1) (v 0+v 3-v 5) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 0-v 3) (v 0+v 3-v 5) (v 0+v 4-v 2) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 4-v 2)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 0-v 3) (v 0+v 3-v 5) (v 0+v 1-v 2) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 1-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 3-v 5) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 4-v 2) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 1-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 5) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 4-v 2) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 2)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 3)=0 at m39
  simp only [cofactor,zero] at m39
  have m41 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 5) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 1-v 3)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 3-v 5) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m42
  unfold cofactor at m42
  have m43 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 4-v 2) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 4-v 2) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 4-v 2)=0 at m43
  unfold cofactor at m43
  have m44 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 5) (v 0+v 4-v 2) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 4-v 2) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 4-v 2)=0 at m44
  unfold cofactor at m44
  have m45 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 2-v 1) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 2-v 5)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 3-v 5) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 3-v 2)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 4-v 2) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 4-v 2) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 4-v 5)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 5) (v 0+v 0-v 3) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m49
  simp only [cofactor,zero] at m49
  have c1 : ((-7:ℝ)*v 0 + (13:ℝ)*v 1) = 0 := by
    have vanishes : (55440:ℝ)*(((-7:ℝ)*v 0 + (13:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (-166320:ℝ)*m0 + (221396:ℝ)*m1 + (121688:ℝ)*m2 + (-441210:ℝ)*m3 + (1524236:ℝ)*m4 + (-1245930:ℝ)*m5 + (-39674:ℝ)*m6 + (-65324:ℝ)*m7 + (-239518:ℝ)*m8 + (906696:ℝ)*m9 + (-579090:ℝ)*m10 + (1350888:ℝ)*m11 + (-392448:ℝ)*m12 + (64680:ℝ)*m13 + (-44560:ℝ)*m14 + (574672:ℝ)*m15 + (-1703744:ℝ)*m16 + (694807:ℝ)*m17 + (-199920:ℝ)*m18 + (940766:ℝ)*m19 + (-86042:ℝ)*m20 + (-1158628:ℝ)*m21 + (689947:ℝ)*m22 + (223922:ℝ)*m23 + (575986:ℝ)*m24 + (372583:ℝ)*m25 + (-1540308:ℝ)*m26 + (327768:ℝ)*m27 + (-964322:ℝ)*m29 + (-648592:ℝ)*m30 + (236880:ℝ)*m31 + (-1021042:ℝ)*m32 + (-83160:ℝ)*m33 + (267960:ℝ)*m34 + (64680:ℝ)*m35 + (494788:ℝ)*m36 + (-101640:ℝ)*m37 + (-247744:ℝ)*m38 + (-258622:ℝ)*m39 + (361676:ℝ)*m41 + (277200:ℝ)*m42 + (55440:ℝ)*m43 + (18480:ℝ)*m44 + (-27720:ℝ)*m45 + (166320:ℝ)*m46 + (97020:ℝ)*m47 + (-55440:ℝ)*m48 + (110880:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (55440:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (13:ℝ)*v 2) = 0 := by
    have vanishes : (18480:ℝ)*(((-1:ℝ)*v 0 + (13:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (9240:ℝ)*m0 + (-118244:ℝ)*m1 + (-44212:ℝ)*m2 + (-83930:ℝ)*m3 + (910476:ℝ)*m4 + (-724150:ℝ)*m5 + (175146:ℝ)*m6 + (-270564:ℝ)*m7 + (-75898:ℝ)*m8 + (865816:ℝ)*m9 + (-321450:ℝ)*m10 + (1116808:ℝ)*m11 + (-288568:ℝ)*m12 + (-36960:ℝ)*m13 + (-145580:ℝ)*m14 + (342832:ℝ)*m15 + (-1295504:ℝ)*m16 + (391527:ℝ)*m17 + (41440:ℝ)*m18 + (504206:ℝ)*m19 + (-344982:ℝ)*m20 + (-673168:ℝ)*m21 + (590307:ℝ)*m22 + (-78158:ℝ)*m23 + (656566:ℝ)*m24 + (117743:ℝ)*m25 + (-1062908:ℝ)*m26 + (325528:ℝ)*m27 + (-406342:ℝ)*m29 + (-392112:ℝ)*m30 + (143360:ℝ)*m31 + (-781462:ℝ)*m32 + (-15400:ℝ)*m33 + (98560:ℝ)*m34 + (-36960:ℝ)*m35 + (159628:ℝ)*m36 + (12320:ℝ)*m37 + (18536:ℝ)*m38 + (-184002:ℝ)*m39 + (182756:ℝ)*m41 + (24640:ℝ)*m42 + (36960:ℝ)*m43 + (-147840:ℝ)*m44 + (-18480:ℝ)*m45 + (110880:ℝ)*m46 + (4620:ℝ)*m47 + (-36960:ℝ)*m48 + (73920:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (18480:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (13:ℝ)*v 3) = 0 := by
    have vanishes : (166320:ℝ)*(((-3:ℝ)*v 0 + (13:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (-110880:ℝ)*m0 + (-1736588:ℝ)*m1 + (270466:ℝ)*m2 + (-884730:ℝ)*m3 + (8861692:ℝ)*m4 + (-7051380:ℝ)*m5 + (727022:ℝ)*m6 + (-1472128:ℝ)*m7 + (-957116:ℝ)*m8 + (9497712:ℝ)*m9 + (-3439500:ℝ)*m10 + (9733416:ℝ)*m11 + (-3172176:ℝ)*m12 + (323400:ℝ)*m13 + (-2197760:ℝ)*m14 + (4546304:ℝ)*m15 + (-14747488:ℝ)*m16 + (4394279:ℝ)*m17 + (1206240:ℝ)*m18 + (5068792:ℝ)*m19 + (-4503994:ℝ)*m20 + (-6939116:ℝ)*m21 + (5902679:ℝ)*m22 + (-508796:ℝ)*m23 + (8093762:ℝ)*m24 + (-30379:ℝ)*m25 + (-10920756:ℝ)*m26 + (2848776:ℝ)*m27 + (-2826994:ℝ)*m29 + (-5396384:ℝ)*m30 + (-300720:ℝ)*m31 + (-7338584:ℝ)*m32 + (-656040:ℝ)*m33 + (2300760:ℝ)*m34 + (323400:ℝ)*m35 + (1270556:ℝ)*m36 + (-748440:ℝ)*m37 + (809872:ℝ)*m38 + (-2160704:ℝ)*m39 + (1629292:ℝ)*m41 + (2346960:ℝ)*m42 + (277200:ℝ)*m43 + (92400:ℝ)*m44 + (-138600:ℝ)*m45 + (831600:ℝ)*m46 + (485100:ℝ)*m47 + (-277200:ℝ)*m48 + (1275120:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (166320:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (13:ℝ)*v 4) = 0 := by
    have vanishes : (9240:ℝ)*(((-9:ℝ)*v 0 + (13:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (-78540:ℝ)*m0 + (26096:ℝ)*m1 + (116543:ℝ)*m2 + (-32340:ℝ)*m3 + (90776:ℝ)*m4 + (-80955:ℝ)*m5 + (-124664:ℝ)*m6 + (169666:ℝ)*m7 + (-78733:ℝ)*m8 + (-120204:ℝ)*m9 + (-13275:ℝ)*m10 + (-127512:ℝ)*m11 + (-65688:ℝ)*m12 + (73920:ℝ)*m13 + (31940:ℝ)*m14 + (32872:ℝ)*m15 + (192976:ℝ)*m16 + (-20318:ℝ)*m17 + (-152040:ℝ)*m18 + (23411:ℝ)*m19 + (176308:ℝ)*m20 + (-25528:ℝ)*m21 + (6052:ℝ)*m22 + (-15193:ℝ)*m23 + (-13964:ℝ)*m24 + (1543:ℝ)*m25 + (-20328:ℝ)*m26 + (-8232:ℝ)*m27 + (-34292:ℝ)*m29 + (-14392:ℝ)*m30 + (-97440:ℝ)*m31 + (48983:ℝ)*m32 + (-9240:ℝ)*m33 + (-36960:ℝ)*m34 + (73920:ℝ)*m35 + (70588:ℝ)*m36 + (-64680:ℝ)*m37 + (-65464:ℝ)*m38 + (18473:ℝ)*m39 + (10136:ℝ)*m41 + (110880:ℝ)*m42 + (-73920:ℝ)*m43 + (295680:ℝ)*m44 + (36960:ℝ)*m45 + (-101640:ℝ)*m46 + (-9240:ℝ)*m47 + (73920:ℝ)*m48 + (-27720:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (9240:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
    have vanishes : (15120:ℝ)*(((-4:ℝ)*v 0 + (13:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (-35280:ℝ)*m0 + (-155708:ℝ)*m1 + (108766:ℝ)*m2 + (-48090:ℝ)*m3 + (710332:ℝ)*m4 + (-566160:ℝ)*m5 + (10142:ℝ)*m6 + (-36568:ℝ)*m7 + (-89576:ℝ)*m8 + (707952:ℝ)*m9 + (-289320:ℝ)*m10 + (689136:ℝ)*m11 + (-276696:ℝ)*m12 + (53760:ℝ)*m13 + (-163640:ℝ)*m14 + (377384:ℝ)*m15 + (-1079848:ℝ)*m16 + (319679:ℝ)*m17 + (62160:ℝ)*m18 + (404932:ℝ)*m19 + (-291754:ℝ)*m20 + (-527036:ℝ)*m21 + (457559:ℝ)*m22 + (-56696:ℝ)*m23 + (649202:ℝ)*m24 + (-23839:ℝ)*m25 + (-845796:ℝ)*m26 + (222936:ℝ)*m27 + (-196594:ℝ)*m29 + (-451304:ℝ)*m30 + (-68880:ℝ)*m31 + (-561284:ℝ)*m32 + (-61320:ℝ)*m33 + (191520:ℝ)*m34 + (53760:ℝ)*m35 + (87836:ℝ)*m36 + (-90720:ℝ)*m37 + (84952:ℝ)*m38 + (-167804:ℝ)*m39 + (115612:ℝ)*m41 + (255360:ℝ)*m42 + (-10080:ℝ)*m43 + (127680:ℝ)*m44 + (5040:ℝ)*m45 + (-30240:ℝ)*m46 + (31500:ℝ)*m47 + (10080:ℝ)*m48 + (110880:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (15120:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram056
#print axioms Erdos132.NineIntegralGram056.spectrum
