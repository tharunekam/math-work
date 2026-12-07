import NineGramPencil

namespace Erdos132.NineIntegralGram116
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 116. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4ab49c49551b51349466c6e3440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (4:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (2:ℝ)*v 3) = 0 ∧
    ((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (2:ℝ)*v 4) = 0 ∧
    ((3:ℝ)*v 0 + (-4:ℝ)*v 1 + (2:ℝ)*v 5) = 0 ∧
    ((13:ℝ)*v 0^2 + (-20:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 3-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 4-v 4) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 4-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 3-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 3) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 1+v 3-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 3) (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 3-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 3) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 3-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 4-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 3-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 4-v 4) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 4-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 3-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 3-v 3) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 3-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 4-v 4) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 4-v 2) (v 1+v 3-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 4-v 4) (v 0+v 3-v 3) (v 1+v 0-v 5) (v 1+v 4-v 2) (v 1+v 3-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 2) (v 0+v 0-v 4) (v 0+v 3-v 2) (v 0+v 3-v 3) (v 1+v 0-v 5) (v 1+v 3-v 5) (v 1+v 3-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 3-v 3) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 3-v 3) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 4-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 0-v 4) (v 0+v 3-v 3) (v 0+v 4-v 4) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 4-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 0-v 4) (v 0+v 3-v 3) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 3-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 3) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 2)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 3) (v 0+v 4-v 4) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 2)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 3) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 3-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 3) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 3-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 3-v 2)=0 at m38
  simp only [cofactor,zero] at m38
  have m40 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 2+v 0-v 1) (v 2+v 0-v 3) (v 2+v 2-v 8)=0 at m40
  simp only [cofactor,zero] at m40
  have m42 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 2)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 4-v 2)=0 at m44
  simp only [cofactor,zero] at m44
  have m46 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 3)=0 at m46
  simp only [cofactor,zero] at m46
  have m48 := minor real 1 3 4 3 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 3 4 3 4 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 1 3 4 3 4 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m50
  simp only [cofactor,zero] at m50
  have m52 := minor real 3 4 8 3 4 8
  change cofactor (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 3+v 1-v 2) (v 3+v 2-v 3) (v 3+v 3-v 8)=0 at m52
  simp only [cofactor,zero] at m52
  have c2 : ((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (144:ℝ)*(((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (4:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (72:ℝ)*m0 + (-118:ℝ)*m1 + (-280:ℝ)*m2 + (-280:ℝ)*m3 + (-144:ℝ)*m4 + (822:ℝ)*m5 + (64:ℝ)*m6 + (172:ℝ)*m7 + (28:ℝ)*m8 + (-144:ℝ)*m9 + (-264:ℝ)*m10 + (467:ℝ)*m11 + (-400:ℝ)*m12 + (190:ℝ)*m13 + (-561:ℝ)*m14 + (1394:ℝ)*m15 + (82:ℝ)*m16 + (-356:ℝ)*m17 + (1214:ℝ)*m18 + (-1566:ℝ)*m19 + (155:ℝ)*m20 + (-38:ℝ)*m21 + (-385:ℝ)*m22 + (194:ℝ)*m23 + (-190:ℝ)*m24 + (563:ℝ)*m25 + (-421:ℝ)*m26 + (374:ℝ)*m27 + (136:ℝ)*m28 + (97:ℝ)*m29 + (124:ℝ)*m30 + (233:ℝ)*m31 + (88:ℝ)*m32 + (-82:ℝ)*m33 + (-208:ℝ)*m34 + (320:ℝ)*m35 + (248:ℝ)*m36 + (-172:ℝ)*m37 + (284:ℝ)*m38 + (-72:ℝ)*m40 + (144:ℝ)*m42 + (-144:ℝ)*m44 + (-288:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (2:ℝ)*v 3) = 0 := by
    have vanishes : (48:ℝ)*(((-1:ℝ)*v 0 + (2:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (24:ℝ)*m0 + (34:ℝ)*m1 + (-272:ℝ)*m2 + (-272:ℝ)*m3 + (48:ℝ)*m4 + (462:ℝ)*m5 + (-32:ℝ)*m6 + (76:ℝ)*m7 + (124:ℝ)*m8 + (48:ℝ)*m9 + (-168:ℝ)*m10 + (239:ℝ)*m11 + (32:ℝ)*m12 + (-50:ℝ)*m13 + (-237:ℝ)*m14 + (170:ℝ)*m15 + (82:ℝ)*m16 + (-164:ℝ)*m17 + (46:ℝ)*m18 + (-150:ℝ)*m19 + (47:ℝ)*m20 + (18:ℝ)*m21 + (-221:ℝ)*m22 + (-14:ℝ)*m23 + (-46:ℝ)*m24 + (215:ℝ)*m25 + (-161:ℝ)*m26 + (22:ℝ)*m27 + (-16:ℝ)*m28 + (205:ℝ)*m29 + (-188:ℝ)*m30 + (189:ℝ)*m31 + (-8:ℝ)*m32 + (54:ℝ)*m33 + (80:ℝ)*m34 + (32:ℝ)*m35 + (144:ℝ)*m36 + (-76:ℝ)*m37 + (188:ℝ)*m38 + (-24:ℝ)*m40 + (48:ℝ)*m42 + (48:ℝ)*m44 + (-96:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (2:ℝ)*v 4) = 0 := by
    have vanishes : (144:ℝ)*(((1:ℝ)*v 0 + (-2:ℝ)*v 1 + (2:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-216:ℝ)*m0 + (-238:ℝ)*m1 + (752:ℝ)*m2 + (752:ℝ)*m3 + (-288:ℝ)*m4 + (-978:ℝ)*m5 + (-32:ℝ)*m6 + (-212:ℝ)*m7 + (-500:ℝ)*m8 + (-144:ℝ)*m9 + (600:ℝ)*m10 + (-769:ℝ)*m11 + (-232:ℝ)*m12 + (166:ℝ)*m13 + (627:ℝ)*m14 + (122:ℝ)*m15 + (-230:ℝ)*m16 + (412:ℝ)*m17 + (374:ℝ)*m18 + (-918:ℝ)*m19 + (-1:ℝ)*m20 + (-62:ℝ)*m21 + (611:ℝ)*m22 + (218:ℝ)*m23 + (266:ℝ)*m24 + (-745:ℝ)*m25 + (431:ℝ)*m26 + (110:ℝ)*m27 + (40:ℝ)*m28 + (-611:ℝ)*m29 + (1252:ℝ)*m30 + (-571:ℝ)*m31 + (-8:ℝ)*m32 + (-58:ℝ)*m33 + (-112:ℝ)*m34 + (-160:ℝ)*m35 + (-448:ℝ)*m36 + (212:ℝ)*m37 + (-484:ℝ)*m38 + (216:ℝ)*m40 + (-144:ℝ)*m42 + (-144:ℝ)*m44 + (288:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((3:ℝ)*v 0 + (-4:ℝ)*v 1 + (2:ℝ)*v 5) = 0 := by
    have vanishes : (144:ℝ)*(((3:ℝ)*v 0 + (-4:ℝ)*v 1 + (2:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (-216:ℝ)*m0 + (-178:ℝ)*m1 + (1568:ℝ)*m2 + (1568:ℝ)*m3 + (-432:ℝ)*m4 + (-2526:ℝ)*m5 + (256:ℝ)*m6 + (-284:ℝ)*m7 + (-716:ℝ)*m8 + (-432:ℝ)*m9 + (744:ℝ)*m10 + (-1039:ℝ)*m11 + (-88:ℝ)*m12 + (634:ℝ)*m13 + (573:ℝ)*m14 + (-922:ℝ)*m15 + (-410:ℝ)*m16 + (772:ℝ)*m17 + (-214:ℝ)*m18 + (2070:ℝ)*m19 + (-415:ℝ)*m20 + (-2:ℝ)*m21 + (941:ℝ)*m22 + (-10:ℝ)*m23 + (230:ℝ)*m24 + (-727:ℝ)*m25 + (689:ℝ)*m26 + (-46:ℝ)*m27 + (-56:ℝ)*m28 + (-845:ℝ)*m29 + (-116:ℝ)*m30 + (-901:ℝ)*m31 + (136:ℝ)*m32 + (-550:ℝ)*m33 + (-688:ℝ)*m34 + (128:ℝ)*m35 + (-688:ℝ)*m36 + (284:ℝ)*m37 + (-844:ℝ)*m38 + (216:ℝ)*m40 + (-144:ℝ)*m42 + (-432:ℝ)*m44 + (288:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c1 : ((13:ℝ)*v 0^2 + (-20:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2) = 0 := by
    have vanishes : (432:ℝ)*(((13:ℝ)*v 0^2 + (-20:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2)*v 1) = 0 := by
      linear_combination (17208:ℝ)*m0 + (33386:ℝ)*m1 + (-49792:ℝ)*m2 + (-49792:ℝ)*m3 + (21312:ℝ)*m4 + (34806:ℝ)*m5 + (7264:ℝ)*m6 + (28108:ℝ)*m7 + (49420:ℝ)*m8 + (9648:ℝ)*m9 + (-72840:ℝ)*m10 + (77219:ℝ)*m11 + (41216:ℝ)*m12 + (1846:ℝ)*m13 + (-91209:ℝ)*m14 + (-80254:ℝ)*m15 + (26650:ℝ)*m16 + (-44852:ℝ)*m17 + (-74650:ℝ)*m18 + (334818:ℝ)*m19 + (-15181:ℝ)*m20 + (11578:ℝ)*m21 + (-63865:ℝ)*m22 + (-30886:ℝ)*m23 + (-26470:ℝ)*m24 + (88043:ℝ)*m25 + (-46765:ℝ)*m26 + (-22930:ℝ)*m27 + (-17312:ℝ)*m28 + (71161:ℝ)*m29 + (-282908:ℝ)*m30 + (55433:ℝ)*m31 + (-56:ℝ)*m32 + (-11842:ℝ)*m33 + (-208:ℝ)*m34 + (25088:ℝ)*m35 + (44288:ℝ)*m36 + (-20620:ℝ)*m37 + (44204:ℝ)*m38 + (-12168:ℝ)*m40 + (12672:ℝ)*m42 + (10080:ℝ)*m43 + (9648:ℝ)*m44 + (-40608:ℝ)*m46 + (1152:ℝ)*m48 + (2592:ℝ)*m49 + (-3456:ℝ)*m50 + (432:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (432:ℝ) ≠ 0) (mul_ne_zero bad nz1)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram116
#print axioms Erdos132.NineIntegralGram116.spectrum
