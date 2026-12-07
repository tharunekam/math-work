import NineGramPencil

namespace Erdos132.NineIntegralGram455
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 455. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x471940088a2c0b1a6a164a688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-2:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 5) = 0 ∧
    ((3:ℝ)*v 0^2 + (-12:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 1-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 1-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 0) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 1-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 1-v 0)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 3-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 1-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 1-v 3) (v 2+v 1-v 5) (v 2+v 2-v 2) (v 2+v 1-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 1) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 1-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 1) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 1-v 0)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 4) (v 0+v 2-v 3) (v 0+v 1-v 2) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 1+v 1-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 1-v 4)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 4) (v 0+v 2-v 3) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 1-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 4) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 1-v 4) (v 2+v 1-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m40
  simp only [cofactor,zero] at m40
  have m42 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 3-v 2) (v 0+v 2-v 3) (v 0+v 1-v 3) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 3-v 1) (v 2+v 2-v 2) (v 2+v 1-v 0)=0 at m42
  unfold cofactor at m42
  have m43 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 3-v 8)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 2-v 0)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 1-v 2)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 1-v 1)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 7 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 4) (v 3+v 0-v 2) (v 3+v 2-v 1) (v 3+v 1-v 2)=0 at m48
  simp only [cofactor,zero] at m48
  have c2 : ((-3:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 2) = 0 := by
    have vanishes : (1924560:ℝ)*(((-3:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (17400954:ℝ)*m0 + (1383695:ℝ)*m1 + (-12528713:ℝ)*m2 + (-40378176:ℝ)*m3 + (55940922:ℝ)*m4 + (-23507046:ℝ)*m5 + (4220337:ℝ)*m6 + (2551503:ℝ)*m7 + (-13565772:ℝ)*m8 + (8062710:ℝ)*m9 + (14443812:ℝ)*m10 + (33142195:ℝ)*m11 + (-2480758:ℝ)*m12 + (-44818014:ℝ)*m13 + (4862829:ℝ)*m14 + (53721898:ℝ)*m15 + (-1565889:ℝ)*m16 + (-9928872:ℝ)*m17 + (-13779612:ℝ)*m18 + (28654506:ℝ)*m19 + (-4850274:ℝ)*m20 + (-29951634:ℝ)*m21 + (-25101360:ℝ)*m22 + (25101360:ℝ)*m23 + (-25811568:ℝ)*m25 + (-24656508:ℝ)*m26 + (39456720:ℝ)*m27 + (-4373676:ℝ)*m28 + (-40450752:ℝ)*m29 + (-12302496:ℝ)*m30 + (-9537804:ℝ)*m31 + (3477318:ℝ)*m32 + (856332:ℝ)*m33 + (27558900:ℝ)*m34 + (6454230:ℝ)*m35 + (-4117392:ℝ)*m36 + (-14212152:ℝ)*m37 + (30420618:ℝ)*m38 + (22961340:ℝ)*m39 + (14443812:ℝ)*m40 + (25751304:ℝ)*m42 + (78732:ℝ)*m43 + (4209408:ℝ)*m44 + (4182840:ℝ)*m45 + (-5285736:ℝ)*m46 + (-1924560:ℝ)*m47 + (427680:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1924560:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 3) = 0 := by
    have vanishes : (1924560:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-52818:ℝ)*m0 + (2054285:ℝ)*m1 + (1590541:ℝ)*m2 + (1460592:ℝ)*m3 + (-3703914:ℝ)*m4 + (497142:ℝ)*m5 + (-733029:ℝ)*m6 + (-259251:ℝ)*m7 + (1274724:ℝ)*m8 + (1878090:ℝ)*m9 + (-367524:ℝ)*m10 + (-1430135:ℝ)*m11 + (2274446:ℝ)*m12 + (1254678:ℝ)*m13 + (-20553:ℝ)*m14 + (-2802026:ℝ)*m15 + (364773:ℝ)*m16 + (858384:ℝ)*m17 + (1060884:ℝ)*m18 + (-4120362:ℝ)*m19 + (-1548822:ℝ)*m20 + (1654458:ℝ)*m21 + (3203280:ℝ)*m22 + (-3203280:ℝ)*m23 + (-1169424:ℝ)*m25 + (-1209924:ℝ)*m26 + (557280:ℝ)*m27 + (-1405188:ℝ)*m28 + (1294704:ℝ)*m29 + (1756512:ℝ)*m30 + (-103572:ℝ)*m31 + (592314:ℝ)*m32 + (926316:ℝ)*m33 + (-3428460:ℝ)*m34 + (110850:ℝ)*m35 + (624024:ℝ)*m36 + (1240704:ℝ)*m37 + (-2868546:ℝ)*m38 + (-1290060:ℝ)*m39 + (-367524:ℝ)*m40 + (-1305288:ℝ)*m42 + (-26244:ℝ)*m43 + (-1296:ℝ)*m44 + (-336960:ℝ)*m45 + (15552:ℝ)*m46 + (427680:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1924560:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (1924560:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (17853258:ℝ)*m0 + (1218995:ℝ)*m1 + (-11695601:ℝ)*m2 + (-43020072:ℝ)*m3 + (57827574:ℝ)*m4 + (-23461362:ℝ)*m5 + (4141929:ℝ)*m6 + (2048331:ℝ)*m7 + (-14752584:ℝ)*m8 + (9376530:ℝ)*m9 + (15761844:ℝ)*m10 + (34900975:ℝ)*m11 + (-3457726:ℝ)*m12 + (-47622558:ℝ)*m13 + (4425753:ℝ)*m14 + (58300126:ℝ)*m15 + (-2672673:ℝ)*m16 + (-9628524:ℝ)*m17 + (-14966424:ℝ)*m18 + (31106862:ℝ)*m19 + (-4194498:ℝ)*m20 + (-31512018:ℝ)*m21 + (-27317520:ℝ)*m22 + (27317520:ℝ)*m23 + (-26418096:ℝ)*m25 + (-25350516:ℝ)*m26 + (40506480:ℝ)*m27 + (-3428892:ℝ)*m28 + (-42935184:ℝ)*m29 + (-13253112:ℝ)*m30 + (-9841068:ℝ)*m31 + (2296986:ℝ)*m32 + (497664:ℝ)*m33 + (30693600:ℝ)*m34 + (5877510:ℝ)*m35 + (-4721004:ℝ)*m36 + (-16011324:ℝ)*m37 + (33074826:ℝ)*m38 + (24652620:ℝ)*m39 + (15761844:ℝ)*m40 + (28387368:ℝ)*m42 + (-1067256:ℝ)*m43 + (3737016:ℝ)*m44 + (5976180:ℝ)*m45 + (-5871852:ℝ)*m46 + (-962280:ℝ)*m47 + (427680:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1924560:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-2:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (53460:ℝ)*(((-2:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-317667:ℝ)*m0 + (-53030:ℝ)*m1 + (247784:ℝ)*m2 + (647433:ℝ)*m3 + (-839781:ℝ)*m4 + (398853:ℝ)*m5 + (-72831:ℝ)*m6 + (-102054:ℝ)*m7 + (253341:ℝ)*m8 + (-71745:ℝ)*m9 + (-294246:ℝ)*m10 + (-551140:ℝ)*m11 + (99769:ℝ)*m12 + (707727:ℝ)*m13 + (-85467:ℝ)*m14 + (-947164:ℝ)*m15 + (17502:ℝ)*m16 + (111996:ℝ)*m17 + (253341:ℝ)*m18 + (-484893:ℝ)*m19 + (109362:ℝ)*m20 + (525972:ℝ)*m21 + (416610:ℝ)*m22 + (-416610:ℝ)*m23 + (374004:ℝ)*m25 + (380484:ℝ)*m26 + (-523260:ℝ)*m27 + (83268:ℝ)*m28 + (588546:ℝ)*m29 + (176148:ℝ)*m30 + (133542:ℝ)*m31 + (-94794:ℝ)*m32 + (-12636:ℝ)*m33 + (-475740:ℝ)*m34 + (-89610:ℝ)*m35 + (119556:ℝ)*m36 + (222966:ℝ)*m37 + (-586734:ℝ)*m38 + (-315360:ℝ)*m39 + (-294246:ℝ)*m40 + (-339012:ℝ)*m42 + (-7776:ℝ)*m43 + (20736:ℝ)*m44 + (-8100:ℝ)*m45 + (-34992:ℝ)*m46 + (-26730:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (53460:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c1 : ((3:ℝ)*v 0^2 + (-12:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
    have vanishes : (1924560:ℝ)*(((3:ℝ)*v 0^2 + (-12:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2)*v 0) = 0 := by
      linear_combination (-20233923:ℝ)*m0 + (-2656195:ℝ)*m1 + (17132836:ℝ)*m2 + (40839957:ℝ)*m3 + (-54864324:ℝ)*m4 + (24109722:ℝ)*m5 + (-4664319:ℝ)*m6 + (-5101251:ℝ)*m7 + (18417564:ℝ)*m8 + (-4530000:ℝ)*m9 + (-20027844:ℝ)*m10 + (-33371075:ℝ)*m11 + (9520151:ℝ)*m12 + (45299733:ℝ)*m13 + (-4516818:ℝ)*m14 + (-60350351:ℝ)*m15 + (4828458:ℝ)*m16 + (9281169:ℝ)*m17 + (18364104:ℝ)*m18 + (-33458562:ℝ)*m19 + (6685998:ℝ)*m20 + (33781848:ℝ)*m21 + (27095850:ℝ)*m22 + (-27095850:ℝ)*m23 + (22953996:ℝ)*m25 + (23567166:ℝ)*m26 + (-30194370:ℝ)*m27 + (5306472:ℝ)*m28 + (35586864:ℝ)*m29 + (9577872:ℝ)*m30 + (7387308:ℝ)*m31 + (-4348191:ℝ)*m32 + (200961:ℝ)*m33 + (-31351185:ℝ)*m34 + (-4619460:ℝ)*m35 + (9929709:ℝ)*m36 + (13510179:ℝ)*m37 + (-38288136:ℝ)*m38 + (-18186660:ℝ)*m39 + (-20027844:ℝ)*m40 + (-20952648:ℝ)*m42 + (159651:ℝ)*m43 + (3966894:ℝ)*m44 + (-292005:ℝ)*m45 + (-4420413:ℝ)*m46 + (-3849120:ℝ)*m47 + (106920:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1924560:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram455
#print axioms Erdos132.NineIntegralGram455.spectrum
