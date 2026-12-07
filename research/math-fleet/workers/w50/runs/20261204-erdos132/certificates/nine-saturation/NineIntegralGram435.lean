import NineGramPencil

namespace Erdos132.NineIntegralGram435
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 435. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x11811908044a218b1b4a1651688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((1:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 3) = 0 ∧
    ((3:ℝ)*v 0 + (-2:ℝ)*v 2 + (1:ℝ)*v 4) = 0 ∧
    ((-5:ℝ)*v 0 + (1:ℝ)*v 5) = 0 ∧
    ((12:ℝ)*v 0^2 + (-9:ℝ)*v 0*v 2 + (1:ℝ)*v 2^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 1-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m3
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
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 1-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 1-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 1-v 1) (v 2+v 2-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 1-v 1) (v 2+v 1-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 1-v 1) (v 2+v 3-v 0)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 3-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 1-v 1)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 1-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 1) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 1-v 1) (v 2+v 2-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 1) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 1-v 1) (v 2+v 1-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 1) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 1-v 1) (v 2+v 3-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 1-v 2) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 1-v 1)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 1-v 0)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 1-v 1) (v 2+v 2-v 2)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 1-v 1) (v 2+v 1-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 4) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 1-v 3) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 1-v 1) (v 2+v 3-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 4) (v 0+v 2-v 3) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 1-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 2-v 4) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 2) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 1+v 2-v 0) (v 2+v 3-v 1) (v 2+v 1-v 1) (v 2+v 2-v 2)=0 at m41
  unfold cofactor at m41
  have m42 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 3-v 2) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 3-v 0) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 2+v 3-v 1) (v 2+v 1-v 1) (v 2+v 1-v 0)=0 at m42
  unfold cofactor at m42
  have m43 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 3-v 8)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 1-v 2)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 2-v 0)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 1-v 1)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 7 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 1) (v 3+v 0-v 2) (v 3+v 2-v 1) (v 3+v 1-v 2)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (44064:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-238890:ℝ)*m0 + (210163:ℝ)*m1 + (-124332:ℝ)*m2 + (81923:ℝ)*m3 + (-244998:ℝ)*m4 + (316134:ℝ)*m5 + (-80415:ℝ)*m6 + (7992:ℝ)*m7 + (-284325:ℝ)*m8 + (117858:ℝ)*m9 + (399706:ℝ)*m11 + (384539:ℝ)*m12 + (-86298:ℝ)*m13 + (-90207:ℝ)*m14 + (-151226:ℝ)*m15 + (391860:ℝ)*m16 + (7992:ℝ)*m17 + (-274533:ℝ)*m18 + (-46422:ℝ)*m19 + (414966:ℝ)*m20 + (-352152:ℝ)*m21 + (62814:ℝ)*m22 + (352152:ℝ)*m23 + (-86532:ℝ)*m25 + (-76212:ℝ)*m26 + (22692:ℝ)*m27 + (400536:ℝ)*m28 + (115812:ℝ)*m29 + (-160212:ℝ)*m30 + (-120228:ℝ)*m31 + (9648:ℝ)*m32 + (237210:ℝ)*m33 + (-390936:ℝ)*m34 + (-160302:ℝ)*m35 + (-410808:ℝ)*m36 + (600924:ℝ)*m37 + (-3504:ℝ)*m38 + (325320:ℝ)*m39 + (-110910:ℝ)*m40 + (492168:ℝ)*m41 + (-492168:ℝ)*m42 + (-25488:ℝ)*m43 + (193200:ℝ)*m44 + (64416:ℝ)*m45 + (-165456:ℝ)*m46 + (-22032:ℝ)*m47 + (9792:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (44064:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((1:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (4896:ℝ)*(((1:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-33450:ℝ)*m0 + (10055:ℝ)*m1 + (-7044:ℝ)*m2 + (13447:ℝ)*m3 + (-23670:ℝ)*m4 + (40662:ℝ)*m5 + (-13323:ℝ)*m6 + (3024:ℝ)*m7 + (-30753:ℝ)*m8 + (7602:ℝ)*m9 + (48890:ℝ)*m11 + (44575:ℝ)*m12 + (-19578:ℝ)*m13 + (-13323:ℝ)*m14 + (-16258:ℝ)*m15 + (42660:ℝ)*m16 + (3024:ℝ)*m17 + (-30753:ℝ)*m18 + (-6822:ℝ)*m19 + (55662:ℝ)*m20 + (-44424:ℝ)*m21 + (11238:ℝ)*m22 + (44424:ℝ)*m23 + (-2004:ℝ)*m25 + (-3348:ℝ)*m26 + (3828:ℝ)*m27 + (59688:ℝ)*m28 + (17604:ℝ)*m29 + (-32772:ℝ)*m30 + (-17268:ℝ)*m31 + (2592:ℝ)*m32 + (39618:ℝ)*m33 + (-50520:ℝ)*m34 + (-13302:ℝ)*m35 + (-60024:ℝ)*m36 + (79212:ℝ)*m37 + (-7104:ℝ)*m38 + (38616:ℝ)*m39 + (-11286:ℝ)*m40 + (57000:ℝ)*m41 + (-57000:ℝ)*m42 + (-3888:ℝ)*m43 + (11616:ℝ)*m44 + (-7296:ℝ)*m45 + (6336:ℝ)*m46 + (2448:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4896:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((3:ℝ)*v 0 + (-2:ℝ)*v 2 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (5508:ℝ)*(((3:ℝ)*v 0 + (-2:ℝ)*v 2 + (1:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (200013:ℝ)*m0 + (-100397:ℝ)*m1 + (64371:ℝ)*m2 + (-66589:ℝ)*m3 + (153927:ℝ)*m4 + (-248571:ℝ)*m5 + (71316:ℝ)*m6 + (-12339:ℝ)*m7 + (200991:ℝ)*m8 + (-57201:ℝ)*m9 + (-312083:ℝ)*m11 + (-288619:ℝ)*m12 + (99849:ℝ)*m13 + (72540:ℝ)*m14 + (101992:ℝ)*m15 + (-281250:ℝ)*m16 + (-12339:ℝ)*m17 + (199767:ℝ)*m18 + (41139:ℝ)*m19 + (-338136:ℝ)*m20 + (276246:ℝ)*m21 + (-61890:ℝ)*m22 + (-276246:ℝ)*m23 + (30648:ℝ)*m25 + (39294:ℝ)*m26 + (-28284:ℝ)*m27 + (-348714:ℝ)*m28 + (-105966:ℝ)*m29 + (178800:ℝ)*m30 + (101280:ℝ)*m31 + (-13680:ℝ)*m32 + (-234714:ℝ)*m33 + (319866:ℝ)*m34 + (91914:ℝ)*m35 + (363498:ℝ)*m36 + (-492036:ℝ)*m37 + (35646:ℝ)*m38 + (-248052:ℝ)*m39 + (76344:ℝ)*m40 + (-373344:ℝ)*m41 + (373344:ℝ)*m42 + (15012:ℝ)*m43 + (-101370:ℝ)*m44 + (3396:ℝ)*m45 + (28134:ℝ)*m46 + (5508:ℝ)*m47 + (-1224:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (5508:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-5:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (11016:ℝ)*(((-5:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-245982:ℝ)*m0 + (102889:ℝ)*m1 + (-49308:ℝ)*m2 + (99773:ℝ)*m3 + (-216486:ℝ)*m4 + (314622:ℝ)*m5 + (-105093:ℝ)*m6 + (30348:ℝ)*m7 + (-249747:ℝ)*m8 + (73002:ℝ)*m9 + (370858:ℝ)*m11 + (289313:ℝ)*m12 + (-81150:ℝ)*m13 + (-107541:ℝ)*m14 + (-72326:ℝ)*m15 + (323712:ℝ)*m16 + (30348:ℝ)*m17 + (-247299:ℝ)*m18 + (-66726:ℝ)*m19 + (400242:ℝ)*m20 + (-308520:ℝ)*m21 + (91722:ℝ)*m22 + (308520:ℝ)*m23 + (-23820:ℝ)*m25 + (-33228:ℝ)*m26 + (18228:ℝ)*m27 + (417816:ℝ)*m28 + (102420:ℝ)*m29 + (-200028:ℝ)*m30 + (-118428:ℝ)*m31 + (10188:ℝ)*m32 + (270186:ℝ)*m33 + (-388524:ℝ)*m34 + (-100866:ℝ)*m35 + (-433020:ℝ)*m36 + (567948:ℝ)*m37 + (-59520:ℝ)*m38 + (296628:ℝ)*m39 + (-106338:ℝ)*m40 + (433272:ℝ)*m41 + (-433272:ℝ)*m42 + (-23544:ℝ)*m43 + (130272:ℝ)*m44 + (7680:ℝ)*m45 + (-57240:ℝ)*m46 + (-11016:ℝ)*m47 + (2448:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (11016:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((12:ℝ)*v 0^2 + (-9:ℝ)*v 0*v 2 + (1:ℝ)*v 2^2) = 0 := by
    have vanishes : (88128:ℝ)*(((12:ℝ)*v 0^2 + (-9:ℝ)*v 0*v 2 + (1:ℝ)*v 2^2)*v 0) = 0 := by
      linear_combination (-3171570:ℝ)*m0 + (996479:ℝ)*m1 + (-732684:ℝ)*m2 + (1287631:ℝ)*m3 + (-2231982:ℝ)*m4 + (3852126:ℝ)*m5 + (-1177371:ℝ)*m6 + (189000:ℝ)*m7 + (-2951625:ℝ)*m8 + (768426:ℝ)*m9 + (4574354:ℝ)*m11 + (4210903:ℝ)*m12 + (-1801506:ℝ)*m13 + (-1182267:ℝ)*m14 + (-1524850:ℝ)*m15 + (3938292:ℝ)*m16 + (189000:ℝ)*m17 + (-2946729:ℝ)*m18 + (-597582:ℝ)*m19 + (5311662:ℝ)*m20 + (-4280184:ℝ)*m21 + (1031478:ℝ)*m22 + (4280184:ℝ)*m23 + (-192468:ℝ)*m25 + (-290340:ℝ)*m26 + (312180:ℝ)*m27 + (5662584:ℝ)*m28 + (1637892:ℝ)*m29 + (-3074676:ℝ)*m30 + (-1633620:ℝ)*m31 + (201168:ℝ)*m32 + (3669474:ℝ)*m33 + (-4713000:ℝ)*m34 + (-1289814:ℝ)*m35 + (-5608104:ℝ)*m36 + (7471068:ℝ)*m37 + (-643920:ℝ)*m38 + (3684216:ℝ)*m39 + (-1060998:ℝ)*m40 + (5381160:ℝ)*m41 + (-5381160:ℝ)*m42 + (-400896:ℝ)*m43 + (1008336:ℝ)*m44 + (-816672:ℝ)*m45 + (702000:ℝ)*m46 + (264384:ℝ)*m47 + (4896:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (88128:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c1,c3,c4,c5,c2⟩

end Erdos132.NineIntegralGram435
#print axioms Erdos132.NineIntegralGram435.spectrum
