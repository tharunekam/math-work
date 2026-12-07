import NineGramPencil

namespace Erdos132.NineIntegralGram608
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 608. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4921140a041c418a2b5190e4688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-13:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-9:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz4 : v 4 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 3-v 3)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 4-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 4-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 0-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 3-v 3) (v 2+v 4-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 3-v 3) (v 2+v 4-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 3-v 3) (v 2+v 3-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 3-v 3) (v 2+v 0-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 4-v 3) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 4-v 0) (v 2+v 4-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 4-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 4-v 0) (v 2+v 3-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 4-v 3) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 4-v 0) (v 2+v 0-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 4-v 0) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 4-v 2) (v 2+v 3-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 4-v 0) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 4-v 2) (v 2+v 0-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 0-v 4)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 0) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 4-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 0-v 4)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 3) (v 2+v 1-v 5) (v 2+v 3-v 3) (v 2+v 4-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 0) (v 2+v 1-v 5) (v 2+v 3-v 3) (v 2+v 4-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 4) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 3-v 3) (v 2+v 3-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 2+v 1-v 5) (v 2+v 3-v 3) (v 2+v 0-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 1) (v 0+v 4-v 2) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 4-v 0) (v 2+v 3-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 1) (v 0+v 4-v 3) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 4-v 2) (v 2+v 3-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 5) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 2+v 1-v 5) (v 2+v 3-v 0) (v 2+v 0-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 2+v 4-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 4-v 0) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 2+v 4-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 4) (v 0+v 3-v 5) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 2+v 3-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 2+v 0-v 4)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 4-v 2) (v 0+v 4-v 3) (v 1+v 2-v 5) (v 1+v 4-v 3) (v 1+v 4-v 0) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 2+v 4-v 2)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 3) (v 0+v 4-v 2) (v 0+v 3-v 5) (v 1+v 2-v 5) (v 1+v 4-v 3) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 2+v 3-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 2-v 3) (v 0+v 4-v 2) (v 0+v 0-v 0) (v 1+v 2-v 5) (v 1+v 4-v 3) (v 1+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 2+v 0-v 4)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 3) (v 0+v 4-v 3) (v 0+v 3-v 5) (v 1+v 2-v 5) (v 1+v 4-v 0) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 4-v 2) (v 2+v 3-v 0)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 3 3 7 8
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 5) (v 0+v 0-v 0) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 4)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 2) (v 0+v 4-v 3) (v 1+v 3-v 0) (v 1+v 4-v 3) (v 1+v 4-v 0) (v 2+v 3-v 3) (v 2+v 4-v 0) (v 2+v 4-v 2)=0 at m42
  unfold cofactor at m42
  have m43 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 2) (v 0+v 3-v 5) (v 1+v 3-v 0) (v 1+v 4-v 3) (v 1+v 3-v 2) (v 2+v 3-v 3) (v 2+v 4-v 0) (v 2+v 3-v 0)=0 at m43
  unfold cofactor at m43
  have m44 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 3-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 4-v 2)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 3+v 0-v 4) (v 3+v 1-v 0) (v 3+v 4-v 0)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 3+v 0-v 4) (v 3+v 2-v 3) (v 3+v 3-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have c1 : ((-13:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (720:ℝ)*(((-13:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 4) = 0 := by
      linear_combination (47086:ℝ)*m0 + (-17920:ℝ)*m1 + (49210:ℝ)*m2 + (2218:ℝ)*m3 + (27884:ℝ)*m4 + (-102658:ℝ)*m5 + (-81213:ℝ)*m6 + (33280:ℝ)*m7 + (10161:ℝ)*m8 + (30584:ℝ)*m9 + (43834:ℝ)*m10 + (-189973:ℝ)*m11 + (16475:ℝ)*m12 + (144110:ℝ)*m13 + (-219501:ℝ)*m14 + (71647:ℝ)*m15 + (26208:ℝ)*m16 + (-135138:ℝ)*m17 + (-9302:ℝ)*m18 + (144647:ℝ)*m19 + (216784:ℝ)*m20 + (31664:ℝ)*m21 + (31592:ℝ)*m22 + (-26088:ℝ)*m23 + (-139860:ℝ)*m25 + (95140:ℝ)*m26 + (-57060:ℝ)*m27 + (-3128:ℝ)*m28 + (-17012:ℝ)*m29 + (24040:ℝ)*m30 + (5820:ℝ)*m31 + (26732:ℝ)*m32 + (134956:ℝ)*m33 + (-41292:ℝ)*m34 + (-84332:ℝ)*m35 + (22752:ℝ)*m36 + (14220:ℝ)*m37 + (59284:ℝ)*m38 + (-13240:ℝ)*m39 + (-4812:ℝ)*m40 + (-24040:ℝ)*m41 + (-55512:ℝ)*m42 + (-113184:ℝ)*m43 + (-3660:ℝ)*m44 + (-4320:ℝ)*m45 + (2160:ℝ)*m46 + (2580:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (720:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (720:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 4) = 0 := by
      linear_combination (1174:ℝ)*m0 + (14840:ℝ)*m1 + (-830:ℝ)*m2 + (-17558:ℝ)*m3 + (-484:ℝ)*m4 + (2198:ℝ)*m5 + (-8877:ℝ)*m6 + (3760:ℝ)*m7 + (9969:ℝ)*m8 + (-4264:ℝ)*m9 + (3106:ℝ)*m10 + (16043:ℝ)*m11 + (-10165:ℝ)*m12 + (12590:ℝ)*m13 + (6171:ℝ)*m14 + (9823:ℝ)*m15 + (-2208:ℝ)*m16 + (6198:ℝ)*m17 + (-17078:ℝ)*m18 + (-7417:ℝ)*m19 + (-7664:ℝ)*m20 + (-4384:ℝ)*m21 + (-952:ℝ)*m22 + (2088:ℝ)*m23 + (5340:ℝ)*m25 + (-2060:ℝ)*m26 + (-1620:ℝ)*m27 + (1288:ℝ)*m28 + (-1028:ℝ)*m29 + (-920:ℝ)*m30 + (-660:ℝ)*m31 + (-292:ℝ)*m32 + (-596:ℝ)*m33 + (4692:ℝ)*m34 + (-1148:ℝ)*m35 + (5088:ℝ)*m36 + (3180:ℝ)*m37 + (-1244:ℝ)*m38 + (-1240:ℝ)*m39 + (3972:ℝ)*m40 + (920:ℝ)*m41 + (1512:ℝ)*m42 + (3744:ℝ)*m43 + (-60:ℝ)*m44 + (1440:ℝ)*m45 + (-720:ℝ)*m46 + (420:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (720:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (144:ℝ)*(((-7:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 4) = 0 := by
      linear_combination (5834:ℝ)*m0 + (52:ℝ)*m1 + (5702:ℝ)*m2 + (-2614:ℝ)*m3 + (3172:ℝ)*m4 + (-11630:ℝ)*m5 + (-11583:ℝ)*m6 + (4712:ℝ)*m7 + (3291:ℝ)*m8 + (2776:ℝ)*m9 + (6134:ℝ)*m10 + (-20183:ℝ)*m11 + (-287:ℝ)*m12 + (19666:ℝ)*m13 + (-25707:ℝ)*m14 + (10109:ℝ)*m15 + (2544:ℝ)*m16 + (-15054:ℝ)*m17 + (-4186:ℝ)*m18 + (16225:ℝ)*m19 + (24368:ℝ)*m20 + (2872:ℝ)*m21 + (3496:ℝ)*m22 + (-2688:ℝ)*m23 + (-15468:ℝ)*m25 + (11036:ℝ)*m26 + (-7164:ℝ)*m27 + (-40:ℝ)*m28 + (-2380:ℝ)*m29 + (2744:ℝ)*m30 + (516:ℝ)*m31 + (3220:ℝ)*m32 + (16172:ℝ)*m33 + (-3948:ℝ)*m34 + (-10420:ℝ)*m35 + (3936:ℝ)*m36 + (2460:ℝ)*m37 + (6956:ℝ)*m38 + (-1736:ℝ)*m39 + (204:ℝ)*m40 + (-2744:ℝ)*m41 + (-6408:ℝ)*m42 + (-12960:ℝ)*m43 + (-372:ℝ)*m44 + (-288:ℝ)*m45 + (144:ℝ)*m46 + (300:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (720:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 4) = 0 := by
      linear_combination (-302:ℝ)*m0 + (11420:ℝ)*m1 + (-1010:ℝ)*m2 + (-18566:ℝ)*m3 + (-3148:ℝ)*m4 + (11306:ℝ)*m5 + (2121:ℝ)*m6 + (1240:ℝ)*m7 + (4803:ℝ)*m8 + (-8008:ℝ)*m9 + (-98:ℝ)*m10 + (25601:ℝ)*m11 + (-9175:ℝ)*m12 + (2690:ℝ)*m13 + (17637:ℝ)*m14 + (4981:ℝ)*m15 + (-1776:ℝ)*m16 + (13866:ℝ)*m17 + (-16106:ℝ)*m18 + (-14599:ℝ)*m19 + (-21488:ℝ)*m20 + (-7768:ℝ)*m21 + (-3544:ℝ)*m22 + (1296:ℝ)*m23 + (15780:ℝ)*m25 + (-3860:ℝ)*m26 + (-1260:ℝ)*m27 + (-584:ℝ)*m28 + (3364:ℝ)*m29 + (-1640:ℝ)*m30 + (-300:ℝ)*m31 + (-2524:ℝ)*m32 + (-8372:ℝ)*m33 + (4404:ℝ)*m34 + (2524:ℝ)*m35 + (3936:ℝ)*m36 + (2460:ℝ)*m37 + (-5348:ℝ)*m38 + (920:ℝ)*m39 + (4764:ℝ)*m40 + (1640:ℝ)*m41 + (1944:ℝ)*m42 + (8928:ℝ)*m43 + (-1860:ℝ)*m44 + (4320:ℝ)*m45 + (-2160:ℝ)*m46 + (1500:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (720:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c5 : ((-9:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (144:ℝ)*(((-9:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 4) = 0 := by
      linear_combination (5246:ℝ)*m0 + (-2084:ℝ)*m1 + (5426:ℝ)*m2 + (830:ℝ)*m3 + (3340:ℝ)*m4 + (-12170:ℝ)*m5 + (-10137:ℝ)*m6 + (3896:ℝ)*m7 + (1485:ℝ)*m8 + (3880:ℝ)*m9 + (5186:ℝ)*m10 + (-22289:ℝ)*m11 + (1879:ℝ)*m12 + (16462:ℝ)*m13 + (-25533:ℝ)*m14 + (8171:ℝ)*m15 + (2736:ℝ)*m16 + (-15594:ℝ)*m17 + (-646:ℝ)*m18 + (16735:ℝ)*m19 + (25232:ℝ)*m20 + (3880:ℝ)*m21 + (3736:ℝ)*m22 + (-2784:ℝ)*m23 + (-16452:ℝ)*m25 + (10580:ℝ)*m26 + (-6228:ℝ)*m27 + (-88:ℝ)*m28 + (-2404:ℝ)*m29 + (2696:ℝ)*m30 + (588:ℝ)*m31 + (3196:ℝ)*m32 + (15620:ℝ)*m33 + (-4644:ℝ)*m34 + (-9532:ℝ)*m35 + (2592:ℝ)*m36 + (1620:ℝ)*m37 + (6980:ℝ)*m38 + (-1688:ℝ)*m39 + (-732:ℝ)*m40 + (-2696:ℝ)*m41 + (-6264:ℝ)*m42 + (-12960:ℝ)*m43 + (-156:ℝ)*m44 + (-864:ℝ)*m45 + (432:ℝ)*m46 + (-60:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram608
#print axioms Erdos132.NineIntegralGram608.spectrum
