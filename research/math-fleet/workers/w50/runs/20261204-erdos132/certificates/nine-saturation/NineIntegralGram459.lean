import NineGramPencil

namespace Erdos132.NineIntegralGram459
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 459. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x11811a04a0c004ab1b25468a688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-2:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-6:ℝ)*v 0 + (1:ℝ)*v 2 + (1:ℝ)*v 4) = 0 ∧
    ((-2:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 5) = 0 ∧
    ((3:ℝ)*v 0^2 + (-6:ℝ)*v 0*v 2 + (1:ℝ)*v 2^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 1-v 0)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 2-v 1) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 2+v 0-v 2) (v 2+v 3-v 0) (v 2+v 2-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 2) (v 2+v 3-v 0) (v 2+v 1-v 0)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 0-v 2) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 3-v 0) (v 2+v 3-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 0-v 2) (v 2+v 2-v 3) (v 2+v 1-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 2-v 0) (v 2+v 0-v 2) (v 2+v 2-v 3) (v 2+v 2-v 2)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 2-v 3) (v 2+v 3-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 1-v 0) (v 2+v 3-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 2+v 0-v 2) (v 2+v 2-v 2) (v 2+v 3-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 2+v 1-v 5) (v 2+v 3-v 0) (v 2+v 2-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 0) (v 2+v 1-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 3-v 0) (v 2+v 3-v 1)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 1-v 0)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 2-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 3-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 1-v 0) (v 2+v 2-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 1-v 0) (v 2+v 3-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 2-v 2) (v 2+v 3-v 1)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 1) (v 0+v 2-v 1) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 2-v 3)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 1-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 3-v 1)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 2) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 2-v 5) (v 1+v 2-v 1) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 2-v 3) (v 2+v 2-v 2)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 2) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 2-v 1) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 2-v 3) (v 2+v 3-v 1)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 1) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 3-v 0) (v 2+v 2-v 3) (v 2+v 1-v 0)=0 at m41
  unfold cofactor at m41
  have m42 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 3-v 1) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 1+v 2-v 0) (v 2+v 3-v 0) (v 2+v 2-v 3) (v 2+v 2-v 2)=0 at m42
  unfold cofactor at m42
  have m43 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 3-v 8)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 2-v 1)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 1-v 0)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 2-v 2)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 3-v 3)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 3+v 0-v 1) (v 3+v 2-v 0) (v 3+v 3-v 8)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (10692:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-14451:ℝ)*m0 + (71322:ℝ)*m1 + (-84051:ℝ)*m2 + (86811:ℝ)*m3 + (-51765:ℝ)*m4 + (-106967:ℝ)*m6 + (58005:ℝ)*m7 + (56417:ℝ)*m8 + (-115641:ℝ)*m9 + (59859:ℝ)*m10 + (-118517:ℝ)*m11 + (-258415:ℝ)*m12 + (171021:ℝ)*m13 + (30102:ℝ)*m14 + (186214:ℝ)*m15 + (-130356:ℝ)*m16 + (-88155:ℝ)*m17 + (101859:ℝ)*m18 + (-207225:ℝ)*m19 + (203316:ℝ)*m20 + (-377730:ℝ)*m21 + (-174414:ℝ)*m22 + (377730:ℝ)*m23 + (7308:ℝ)*m25 + (-25278:ℝ)*m26 + (-151398:ℝ)*m27 + (104304:ℝ)*m28 + (275580:ℝ)*m29 + (-385740:ℝ)*m30 + (26226:ℝ)*m31 + (33930:ℝ)*m32 + (-12462:ℝ)*m33 + (-166716:ℝ)*m34 + (133290:ℝ)*m35 + (-132678:ℝ)*m36 + (132678:ℝ)*m37 + (-262062:ℝ)*m38 + (129078:ℝ)*m39 + (250956:ℝ)*m40 + (-265968:ℝ)*m41 + (265968:ℝ)*m42 + (1836:ℝ)*m43 + (2376:ℝ)*m44 + (-26172:ℝ)*m45 + (-16992:ℝ)*m46 + (-43596:ℝ)*m47 + (13914:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10692:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-2:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (25272:ℝ)*(((-2:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-9312:ℝ)*m0 + (42045:ℝ)*m1 + (-53190:ℝ)*m2 + (57669:ℝ)*m3 + (-28536:ℝ)*m4 + (-81647:ℝ)*m6 + (35082:ℝ)*m7 + (52733:ℝ)*m8 + (-82836:ℝ)*m9 + (28944:ℝ)*m10 + (-67988:ℝ)*m11 + (-171523:ℝ)*m12 + (117408:ℝ)*m13 + (-3387:ℝ)*m14 + (97018:ℝ)*m15 + (-71712:ℝ)*m16 + (-55998:ℝ)*m17 + (73365:ℝ)*m18 + (-115128:ℝ)*m19 + (112074:ℝ)*m20 + (-205524:ℝ)*m21 + (-93450:ℝ)*m22 + (205524:ℝ)*m23 + (7956:ℝ)*m25 + (-4938:ℝ)*m26 + (-83520:ℝ)*m27 + (65838:ℝ)*m28 + (138204:ℝ)*m29 + (-200412:ℝ)*m30 + (9216:ℝ)*m31 + (13356:ℝ)*m32 + (-4110:ℝ)*m33 + (-86364:ℝ)*m34 + (80316:ℝ)*m35 + (-61884:ℝ)*m36 + (61884:ℝ)*m37 + (-134568:ℝ)*m38 + (63468:ℝ)*m39 + (130104:ℝ)*m40 + (-142200:ℝ)*m41 + (142200:ℝ)*m42 + (2808:ℝ)*m43 + (5616:ℝ)*m44 + (-29736:ℝ)*m45 + (-24120:ℝ)*m46 + (-51048:ℝ)*m47 + (15696:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (25272:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-6:ℝ)*v 0 + (1:ℝ)*v 2 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (277992:ℝ)*(((-6:ℝ)*v 0 + (1:ℝ)*v 2 + (1:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-828726:ℝ)*m0 + (4277931:ℝ)*m1 + (-4990788:ℝ)*m2 + (4972065:ℝ)*m3 + (-3184422:ℝ)*m4 + (-5664695:ℝ)*m6 + (3314016:ℝ)*m7 + (2562569:ℝ)*m8 + (-6348186:ℝ)*m9 + (3492882:ℝ)*m10 + (-6790094:ℝ)*m11 + (-14746999:ℝ)*m12 + (9675714:ℝ)*m13 + (2384619:ℝ)*m14 + (11391958:ℝ)*m15 + (-7885620:ℝ)*m16 + (-5002020:ℝ)*m17 + (5654769:ℝ)*m18 + (-12487878:ℝ)*m19 + (11970654:ℝ)*m20 + (-22283856:ℝ)*m21 + (-10313202:ℝ)*m22 + (22283856:ℝ)*m23 + (312624:ℝ)*m25 + (-1729662:ℝ)*m26 + (-8814888:ℝ)*m27 + (6044106:ℝ)*m28 + (16640280:ℝ)*m29 + (-23069412:ℝ)*m30 + (1618740:ℝ)*m31 + (2073132:ℝ)*m32 + (-759318:ℝ)*m33 + (-9913068:ℝ)*m34 + (7878456:ℝ)*m35 + (-7943184:ℝ)*m36 + (7943184:ℝ)*m37 + (-15646068:ℝ)*m38 + (7735248:ℝ)*m39 + (15054624:ℝ)*m40 + (-15821640:ℝ)*m41 + (15821640:ℝ)*m42 + (19656:ℝ)*m43 + (123552:ℝ)*m44 + (-1210608:ℝ)*m45 + (-834336:ℝ)*m46 + (-2016864:ℝ)*m47 + (686916:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (277992:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-2:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (15444:ℝ)*(((-2:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-23763:ℝ)*m0 + (99420:ℝ)*m1 + (-115929:ℝ)*m2 + (130263:ℝ)*m3 + (-83931:ℝ)*m4 + (-133427:ℝ)*m6 + (73929:ℝ)*m7 + (60491:ℝ)*m8 + (-147303:ℝ)*m9 + (81645:ℝ)*m10 + (-160817:ℝ)*m11 + (-346453:ℝ)*m12 + (223329:ℝ)*m13 + (52200:ℝ)*m14 + (267316:ℝ)*m15 + (-183078:ℝ)*m16 + (-120141:ℝ)*m17 + (142407:ℝ)*m18 + (-298467:ℝ)*m19 + (291684:ℝ)*m20 + (-535842:ℝ)*m21 + (-244158:ℝ)*m22 + (535842:ℝ)*m23 + (5694:ℝ)*m25 + (-35640:ℝ)*m26 + (-206256:ℝ)*m27 + (146892:ℝ)*m28 + (390822:ℝ)*m29 + (-550536:ℝ)*m30 + (32250:ℝ)*m31 + (40848:ℝ)*m32 + (-17634:ℝ)*m33 + (-226644:ℝ)*m34 + (182058:ℝ)*m35 + (-192438:ℝ)*m36 + (192438:ℝ)*m37 + (-373518:ℝ)*m38 + (186270:ℝ)*m39 + (360204:ℝ)*m40 + (-374496:ℝ)*m41 + (374496:ℝ)*m42 + (936:ℝ)*m43 + (-35076:ℝ)*m45 + (-9804:ℝ)*m46 + (-47220:ℝ)*m47 + (10506:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (15444:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((3:ℝ)*v 0^2 + (-6:ℝ)*v 0*v 2 + (1:ℝ)*v 2^2) = 0 := by
    have vanishes : (12636:ℝ)*(((3:ℝ)*v 0^2 + (-6:ℝ)*v 0*v 2 + (1:ℝ)*v 2^2)*v 0) = 0 := by
      linear_combination (-16563:ℝ)*m0 + (42150:ℝ)*m1 + (-53487:ℝ)*m2 + (67701:ℝ)*m3 + (-45237:ℝ)*m4 + (-54319:ℝ)*m6 + (38547:ℝ)*m7 + (27415:ℝ)*m8 + (-90909:ℝ)*m9 + (56727:ℝ)*m10 + (-54307:ℝ)*m11 + (-187691:ℝ)*m12 + (114567:ℝ)*m13 + (32664:ℝ)*m14 + (188360:ℝ)*m15 + (-109890:ℝ)*m16 + (-48573:ℝ)*m17 + (69987:ℝ)*m18 + (-203931:ℝ)*m19 + (165630:ℝ)*m20 + (-298134:ℝ)*m21 + (-132504:ℝ)*m22 + (298134:ℝ)*m23 + (-5850:ℝ)*m25 + (-27228:ℝ)*m26 + (-106992:ℝ)*m27 + (81492:ℝ)*m28 + (197298:ℝ)*m29 + (-299196:ℝ)*m30 + (-5652:ℝ)*m31 + (10944:ℝ)*m32 + (-39072:ℝ)*m33 + (-95886:ℝ)*m34 + (85248:ℝ)*m35 + (-113400:ℝ)*m36 + (113400:ℝ)*m37 + (-207738:ℝ)*m38 + (108414:ℝ)*m39 + (194220:ℝ)*m40 + (-198648:ℝ)*m41 + (198648:ℝ)*m42 + (-2808:ℝ)*m43 + (-3510:ℝ)*m44 + (-7200:ℝ)*m45 + (1926:ℝ)*m46 + (-5976:ℝ)*m47 + (180:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12636:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c1,c3,c4,c5,c2⟩

end Erdos132.NineIntegralGram459
#print axioms Erdos132.NineIntegralGram459.spectrum
