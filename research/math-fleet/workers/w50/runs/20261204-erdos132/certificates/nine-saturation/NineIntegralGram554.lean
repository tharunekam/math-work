import NineGramPencil

namespace Erdos132.NineIntegralGram554
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 554. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9244e35146c94688d4a4d4cc688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (13:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (13:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (13:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (13:ℝ)*v 4) = 0 ∧
    ((-9:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 5) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 4-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 1-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 5) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 0-v 5) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 4-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 3-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 3-v 0) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 4-v 3) (v 2+v 1-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 4-v 3) (v 2+v 3-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 4-v 3) (v 2+v 2-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 2-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 1-v 3)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 3-v 1) (v 2+v 4-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 3-v 1) (v 2+v 3-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 2-v 1) (v 2+v 1-v 4) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 5) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 4-v 3) (v 2+v 1-v 3)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 4-v 3) (v 2+v 3-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 5) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 2-v 1) (v 2+v 1-v 4) (v 2+v 4-v 3) (v 2+v 2-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 1) (v 2+v 1-v 4) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 2+v 1-v 4) (v 2+v 3-v 4) (v 2+v 2-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 4-v 3)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 3-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 2-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 1) (v 0+v 4-v 5) (v 0+v 1-v 4) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 4-v 3) (v 2+v 1-v 3)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 4 5 8
  change cofactor (v 0+v 3-v 1) (v 0+v 4-v 5) (v 0+v 2-v 3) (v 1+v 3-v 0) (v 1+v 4-v 5) (v 1+v 2-v 1) (v 2+v 3-v 1) (v 2+v 4-v 3) (v 2+v 2-v 2)=0 at m40
  unfold cofactor at m40
  have m46 := minor real 1 2 5 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 1+v 2-v 1) (v 4+v 0-v 5) (v 4+v 4-v 8) (v 4+v 2-v 4)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 3+v 0-v 1) (v 3+v 2-v 1) (v 3+v 3-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 3) (v 3+v 0-v 1) (v 3+v 2-v 1) (v 3+v 1-v 2)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 4) (v 3+v 0-v 1) (v 3+v 2-v 1) (v 3+v 3-v 3)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 3+v 0-v 1) (v 3+v 2-v 1) (v 3+v 2-v 4)=0 at m50
  simp only [cofactor,zero] at m50
  have m52 := minor real 1 3 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 2-v 3) (v 2+v 0-v 1) (v 2+v 4-v 3) (v 2+v 2-v 2) (v 3+v 0-v 1) (v 3+v 4-v 4) (v 3+v 2-v 4)=0 at m52
  simp only [cofactor,zero] at m52
  have c1 : ((-7:ℝ)*v 0 + (13:ℝ)*v 1) = 0 := by
    have vanishes : (4032:ℝ)*(((-7:ℝ)*v 0 + (13:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (-50145:ℝ)*m0 + (91031:ℝ)*m1 + (9408:ℝ)*m2 + (33249:ℝ)*m3 + (-62140:ℝ)*m4 + (-35520:ℝ)*m5 + (-89510:ℝ)*m6 + (88759:ℝ)*m7 + (-75275:ℝ)*m8 + (90593:ℝ)*m9 + (-7328:ℝ)*m10 + (-16235:ℝ)*m11 + (37001:ℝ)*m12 + (-20701:ℝ)*m13 + (1456:ℝ)*m14 + (-50862:ℝ)*m15 + (2552:ℝ)*m16 + (13568:ℝ)*m17 + (38774:ℝ)*m18 + (-10976:ℝ)*m19 + (23520:ℝ)*m20 + (-90016:ℝ)*m21 + (110983:ℝ)*m22 + (55421:ℝ)*m23 + (63659:ℝ)*m24 + (41152:ℝ)*m25 + (-83457:ℝ)*m26 + (-40483:ℝ)*m27 + (-39773:ℝ)*m28 + (-27792:ℝ)*m29 + (-41422:ℝ)*m30 + (-78404:ℝ)*m31 + (-11360:ℝ)*m32 + (-16256:ℝ)*m33 + (-26816:ℝ)*m34 + (96065:ℝ)*m35 + (-21905:ℝ)*m36 + (78575:ℝ)*m37 + (22144:ℝ)*m38 + (14140:ℝ)*m39 + (-2592:ℝ)*m40 + (9408:ℝ)*m46 + (4608:ℝ)*m47 + (-576:ℝ)*m48 + (-576:ℝ)*m49 + (6912:ℝ)*m50 + (-2592:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4032:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (13:ℝ)*v 2) = 0 := by
    have vanishes : (80640:ℝ)*(((-3:ℝ)*v 0 + (13:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-1841241:ℝ)*m0 + (1249679:ℝ)*m1 + (-268800:ℝ)*m2 + (2196153:ℝ)*m3 + (-1722916:ℝ)*m4 + (579840:ℝ)*m5 + (-1859990:ℝ)*m6 + (2731051:ℝ)*m7 + (-3284543:ℝ)*m8 + (2537081:ℝ)*m9 + (16288:ℝ)*m10 + (-1467863:ℝ)*m11 + (2294405:ℝ)*m12 + (-1486357:ℝ)*m13 + (49504:ℝ)*m14 + (-807786:ℝ)*m15 + (-693928:ℝ)*m16 + (47360:ℝ)*m17 + (1930550:ℝ)*m18 + (-35840:ℝ)*m19 + (-672000:ℝ)*m20 + (718784:ℝ)*m21 + (2003059:ℝ)*m22 + (1863881:ℝ)*m23 + (554483:ℝ)*m24 + (61888:ℝ)*m25 + (-405045:ℝ)*m26 + (-1261783:ℝ)*m27 + (1085755:ℝ)*m28 + (284160:ℝ)*m29 + (-924130:ℝ)*m30 + (-1879244:ℝ)*m31 + (-423872:ℝ)*m32 + (477472:ℝ)*m33 + (-112064:ℝ)*m34 + (508805:ℝ)*m35 + (-653861:ℝ)*m36 + (1121519:ℝ)*m37 + (38560:ℝ)*m38 + (-784952:ℝ)*m39 + (-11520:ℝ)*m40 + (-268800:ℝ)*m46 + (515520:ℝ)*m47 + (-555840:ℝ)*m48 + (-555840:ℝ)*m49 + (-144000:ℝ)*m50 + (-11520:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (80640:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (13:ℝ)*v 3) = 0 := by
    have vanishes : (1920:ℝ)*(((-4:ℝ)*v 0 + (13:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (-1041:ℝ)*m0 + (-37481:ℝ)*m1 + (-5760:ℝ)*m2 + (11793:ℝ)*m3 + (12844:ℝ)*m4 + (25440:ℝ)*m5 + (15290:ℝ)*m6 + (-12829:ℝ)*m7 + (-3703:ℝ)*m8 + (-8399:ℝ)*m9 + (-1312:ℝ)*m10 + (4817:ℝ)*m11 + (-9395:ℝ)*m12 + (5683:ℝ)*m13 + (-23296:ℝ)*m14 + (29814:ℝ)*m15 + (-10568:ℝ)*m16 + (15040:ℝ)*m17 + (-10970:ℝ)*m18 + (-1600:ℝ)*m19 + (-1920:ℝ)*m20 + (87424:ℝ)*m21 + (-43621:ℝ)*m22 + (-5999:ℝ)*m23 + (-41477:ℝ)*m24 + (-15712:ℝ)*m25 + (63795:ℝ)*m26 + (4657:ℝ)*m27 + (51875:ℝ)*m28 + (40320:ℝ)*m29 + (20110:ℝ)*m30 + (13796:ℝ)*m31 + (8288:ℝ)*m32 + (512:ℝ)*m33 + (-1504:ℝ)*m34 + (-61475:ℝ)*m35 + (8099:ℝ)*m36 + (-37241:ℝ)*m37 + (-13600:ℝ)*m38 + (-17512:ℝ)*m39 + (-960:ℝ)*m40 + (-5760:ℝ)*m46 + (8640:ℝ)*m47 + (-5760:ℝ)*m48 + (-5760:ℝ)*m49 + (-5760:ℝ)*m50 + (-960:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1920:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (13:ℝ)*v 4) = 0 := by
    have vanishes : (26880:ℝ)*(((-1:ℝ)*v 0 + (13:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-469661:ℝ)*m0 + (583979:ℝ)*m1 + (-107520:ℝ)*m2 + (575933:ℝ)*m3 + (-579956:ℝ)*m4 + (13120:ℝ)*m5 + (-482670:ℝ)*m6 + (859671:ℝ)*m7 + (-857083:ℝ)*m8 + (643581:ℝ)*m9 + (-28512:ℝ)*m10 + (-443763:ℝ)*m11 + (693785:ℝ)*m12 + (-256457:ℝ)*m13 + (107744:ℝ)*m14 + (-474866:ℝ)*m15 + (-170888:ℝ)*m16 + (33920:ℝ)*m17 + (665230:ℝ)*m18 + (-49280:ℝ)*m19 + (-94080:ℝ)*m20 + (-342976:ℝ)*m21 + (795839:ℝ)*m22 + (471021:ℝ)*m23 + (338463:ℝ)*m24 + (158208:ℝ)*m25 + (-531465:ℝ)*m26 + (-262323:ℝ)*m27 + (26375:ℝ)*m28 + (-175040:ℝ)*m29 + (-395210:ℝ)*m30 + (-535804:ℝ)*m31 + (-242432:ℝ)*m32 + (166112:ℝ)*m33 + (-29184:ℝ)*m34 + (599385:ℝ)*m35 + (-251641:ℝ)*m36 + (449099:ℝ)*m37 + (128160:ℝ)*m38 + (-70392:ℝ)*m39 + (15360:ℝ)*m40 + (-107520:ℝ)*m46 + (98880:ℝ)*m47 + (-45120:ℝ)*m48 + (-45120:ℝ)*m49 + (17280:ℝ)*m50 + (15360:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (26880:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-9:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
    have vanishes : (576:ℝ)*(((-9:ℝ)*v 0 + (13:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (3639:ℝ)*m0 + (-1601:ℝ)*m1 + (-768:ℝ)*m2 + (-999:ℝ)*m3 + (1300:ℝ)*m4 + (-1392:ℝ)*m5 + (-934:ℝ)*m6 + (-193:ℝ)*m7 + (1133:ℝ)*m8 + (1273:ℝ)*m9 + (-64:ℝ)*m10 + (-643:ℝ)*m11 + (-815:ℝ)*m12 + (379:ℝ)*m13 + (-1456:ℝ)*m14 + (18:ℝ)*m15 + (40:ℝ)*m16 + (64:ℝ)*m17 + (-362:ℝ)*m18 + (-352:ℝ)*m19 + (1824:ℝ)*m20 + (-1184:ℝ)*m21 + (-1345:ℝ)*m22 + (-1787:ℝ)*m23 + (19:ℝ)*m24 + (1136:ℝ)*m25 + (-9:ℝ)*m26 + (1381:ℝ)*m27 + (-853:ℝ)*m28 + (384:ℝ)*m29 + (-14:ℝ)*m30 + (2876:ℝ)*m31 + (176:ℝ)*m32 + (-2608:ℝ)*m33 + (-880:ℝ)*m34 + (-167:ℝ)*m35 + (1079:ℝ)*m36 + (199:ℝ)*m37 + (128:ℝ)*m38 + (428:ℝ)*m39 + (288:ℝ)*m40 + (-768:ℝ)*m46 + (-2592:ℝ)*m47 + (1728:ℝ)*m48 + (1728:ℝ)*m49 + (1728:ℝ)*m50 + (288:ℝ)*m52
    by_contra bad
    exact (mul_ne_zero (by norm_num : (576:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram554
#print axioms Erdos132.NineIntegralGram554.spectrum
