import NineGramPencil

namespace Erdos132.NineIntegralGram234
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 234. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8a1b2a2ec8aaaab2cd4d388b448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (19:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (19:ℝ)*v 2) = 0 ∧
    ((-13:ℝ)*v 0 + (19:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (19:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (19:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 4) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 2-v 5)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 2)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 2-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 4-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 1-v 2) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 1-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 2-v 5) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 2-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 4-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 1-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 1-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 2-v 5) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 4) (v 1+v 2-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 4) (v 1+v 4-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 4-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 1-v 2) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 1-v 4)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 4-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 2) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 1-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 4-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 2) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 1-v 2) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 1+v 1-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 2) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 1+v 2-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 4-v 2) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 1+v 4-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 1+v 1-v 4) (v 1+v 2-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 5) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 4-v 2) (v 1+v 1-v 1) (v 1+v 1-v 4) (v 1+v 4-v 5)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 1+v 1-v 1) (v 1+v 2-v 4) (v 1+v 4-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 5) (v 0+v 4-v 3) (v 1+v 1-v 1) (v 1+v 1-v 2) (v 1+v 4-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 1+v 4-v 5)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 1-v 5) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 1-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 1-v 4)=0 at m37
  unfold cofactor at m37
  have m38 := minor real 1 2 3 4 5 8
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 4-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 4-v 5)=0 at m38
  unfold cofactor at m38
  have m39 := minor real 1 2 3 5 6 8
  change cofactor (v 0+v 3-v 2) (v 0+v 1-v 5) (v 0+v 4-v 3) (v 1+v 3-v 5) (v 1+v 1-v 2) (v 1+v 4-v 2) (v 1+v 3-v 2) (v 1+v 1-v 4) (v 1+v 4-v 5)=0 at m39
  unfold cofactor at m39
  have m40 := minor real 1 2 3 6 7 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 1-v 2) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 1+v 1-v 4) (v 1+v 2-v 4) (v 1+v 4-v 5)=0 at m40
  unfold cofactor at m40
  have m41 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 3)=0 at m42
  simp only [cofactor,zero] at m42
  have m44 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 4-v 5)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 2) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 1-v 1)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 1-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 1-v 1)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 3-v 3)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 3 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m49
  simp only [cofactor,zero] at m49
  have c1 : ((-7:ℝ)*v 0 + (19:ℝ)*v 1) = 0 := by
    have vanishes : (48:ℝ)*(((-7:ℝ)*v 0 + (19:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (-1353:ℝ)*m0 + (1659:ℝ)*m1 + (-2485:ℝ)*m2 + (-1300:ℝ)*m3 + (-195:ℝ)*m4 + (-462:ℝ)*m5 + (-5633:ℝ)*m6 + (-1738:ℝ)*m7 + (-804:ℝ)*m8 + (1926:ℝ)*m9 + (456:ℝ)*m10 + (-2487:ℝ)*m11 + (-1640:ℝ)*m12 + (2031:ℝ)*m13 + (-438:ℝ)*m14 + (-544:ℝ)*m15 + (526:ℝ)*m16 + (-912:ℝ)*m17 + (-456:ℝ)*m19 + (456:ℝ)*m20 + (1421:ℝ)*m21 + (1839:ℝ)*m22 + (631:ℝ)*m23 + (-1753:ℝ)*m24 + (-360:ℝ)*m25 + (-652:ℝ)*m26 + (-217:ℝ)*m27 + (342:ℝ)*m28 + (-1235:ℝ)*m29 + (1262:ℝ)*m30 + (738:ℝ)*m31 + (27:ℝ)*m32 + (414:ℝ)*m33 + (-414:ℝ)*m34 + (544:ℝ)*m35 + (584:ℝ)*m41 + (-1296:ℝ)*m42 + (-400:ℝ)*m44 + (208:ℝ)*m45 + (-304:ℝ)*m46 + (-112:ℝ)*m47 + (96:ℝ)*m48 + (-48:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (19:ℝ)*v 2) = 0 := by
    have vanishes : (3:ℝ)*(((-3:ℝ)*v 0 + (19:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (158:ℝ)*m0 + (-123:ℝ)*m1 + (279:ℝ)*m2 + (164:ℝ)*m3 + (-40:ℝ)*m4 + (-10:ℝ)*m5 + (555:ℝ)*m6 + (137:ℝ)*m7 + (104:ℝ)*m8 + (-191:ℝ)*m9 + (-57:ℝ)*m10 + (244:ℝ)*m11 + (142:ℝ)*m12 + (-187:ℝ)*m13 + (49:ℝ)*m14 + (37:ℝ)*m15 + (-29:ℝ)*m16 + (114:ℝ)*m17 + (57:ℝ)*m19 + (-57:ℝ)*m20 + (-127:ℝ)*m21 + (-165:ℝ)*m22 + (-101:ℝ)*m23 + (188:ℝ)*m24 + (84:ℝ)*m25 + (28:ℝ)*m26 + (-7:ℝ)*m27 + (-76:ℝ)*m28 + (190:ℝ)*m29 + (-202:ℝ)*m30 + (-176:ℝ)*m31 + (-12:ℝ)*m32 + (-108:ℝ)*m33 + (108:ℝ)*m34 + (-37:ℝ)*m35 + (-78:ℝ)*m41 + (139:ℝ)*m42 + (49:ℝ)*m44 + (11:ℝ)*m45 + (38:ℝ)*m46 + (16:ℝ)*m47 + (-11:ℝ)*m48 + (-4:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-13:ℝ)*v 0 + (19:ℝ)*v 3) = 0 := by
    have vanishes : (6:ℝ)*(((-13:ℝ)*v 0 + (19:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (128:ℝ)*m0 + (-363:ℝ)*m1 + (-394:ℝ)*m2 + (85:ℝ)*m3 + (179:ℝ)*m4 + (116:ℝ)*m5 + (-206:ℝ)*m6 + (193:ℝ)*m7 + (59:ℝ)*m8 + (-224:ℝ)*m9 + (57:ℝ)*m10 + (-311:ℝ)*m11 + (-283:ℝ)*m12 + (254:ℝ)*m13 + (13:ℝ)*m14 + (-186:ℝ)*m15 + (116:ℝ)*m16 + (-114:ℝ)*m17 + (-57:ℝ)*m19 + (57:ℝ)*m20 + (-518:ℝ)*m21 + (-24:ℝ)*m22 + (5:ℝ)*m23 + (160:ℝ)*m24 + (-51:ℝ)*m25 + (-321:ℝ)*m26 + (256:ℝ)*m27 + (-19:ℝ)*m28 + (95:ℝ)*m29 + (10:ℝ)*m30 + (172:ℝ)*m31 + (105:ℝ)*m32 + (261:ℝ)*m33 + (-261:ℝ)*m34 + (186:ℝ)*m35 + (65:ℝ)*m41 + (-62:ℝ)*m42 + (-6:ℝ)*m44 + (-6:ℝ)*m45 + (-38:ℝ)*m46 + (12:ℝ)*m47 + (-32:ℝ)*m48 + (-22:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (19:ℝ)*v 4) = 0 := by
    have vanishes : (144:ℝ)*(((-1:ℝ)*v 0 + (19:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (10945:ℝ)*m0 + (-1379:ℝ)*m1 + (31197:ℝ)*m2 + (12580:ℝ)*m3 + (-9893:ℝ)*m4 + (-8482:ℝ)*m5 + (50433:ℝ)*m6 + (3978:ℝ)*m7 + (7364:ℝ)*m8 + (-11302:ℝ)*m9 + (-10032:ℝ)*m10 + (26647:ℝ)*m11 + (15800:ℝ)*m12 + (-18895:ℝ)*m13 + (3406:ℝ)*m14 + (6672:ℝ)*m15 + (-2782:ℝ)*m16 + (15048:ℝ)*m17 + (912:ℝ)*m18 + (6840:ℝ)*m19 + (-7296:ℝ)*m20 + (-2013:ℝ)*m21 + (-14591:ℝ)*m22 + (-9007:ℝ)*m23 + (14617:ℝ)*m24 + (11072:ℝ)*m25 + (3868:ℝ)*m26 + (-8111:ℝ)*m27 + (-8702:ℝ)*m28 + (13547:ℝ)*m29 + (-21966:ℝ)*m30 + (-24970:ℝ)*m31 + (-5379:ℝ)*m32 + (-17118:ℝ)*m33 + (16662:ℝ)*m34 + (-6672:ℝ)*m35 + (-912:ℝ)*m36 + (-912:ℝ)*m37 + (-912:ℝ)*m38 + (1824:ℝ)*m39 + (912:ℝ)*m40 + (-9760:ℝ)*m41 + (13168:ℝ)*m42 + (5952:ℝ)*m44 + (2304:ℝ)*m45 + (3952:ℝ)*m46 + (864:ℝ)*m47 + (-176:ℝ)*m48 + (-64:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (19:ℝ)*v 5) = 0 := by
    have vanishes : (16:ℝ)*(((-4:ℝ)*v 0 + (19:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (1417:ℝ)*m0 + (-1299:ℝ)*m1 + (1965:ℝ)*m2 + (1428:ℝ)*m3 + (-181:ℝ)*m4 + (-50:ℝ)*m5 + (4409:ℝ)*m6 + (1274:ℝ)*m7 + (900:ℝ)*m8 + (-1734:ℝ)*m9 + (-456:ℝ)*m10 + (1695:ℝ)*m11 + (824:ℝ)*m12 + (-1239:ℝ)*m13 + (454:ℝ)*m14 + (128:ℝ)*m15 + (-126:ℝ)*m16 + (912:ℝ)*m17 + (456:ℝ)*m19 + (-456:ℝ)*m20 + (-1509:ℝ)*m21 + (-1319:ℝ)*m22 + (-847:ℝ)*m23 + (1681:ℝ)*m24 + (648:ℝ)*m25 + (-164:ℝ)*m26 + (193:ℝ)*m27 + (-646:ℝ)*m28 + (1691:ℝ)*m29 + (-1694:ℝ)*m30 + (-1298:ℝ)*m31 + (-3:ℝ)*m32 + (-654:ℝ)*m33 + (654:ℝ)*m34 + (-128:ℝ)*m35 + (-656:ℝ)*m41 + (1056:ℝ)*m42 + (416:ℝ)*m44 + (112:ℝ)*m45 + (304:ℝ)*m46 + (80:ℝ)*m47 + (-112:ℝ)*m48 + (-96:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram234
#print axioms Erdos132.NineIntegralGram234.spectrum
