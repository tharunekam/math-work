import NineGramPencil

namespace Erdos132.NineIntegralGram489
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 489. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8e48632614e191aacd88a2e2688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (13:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (13:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (13:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (13:ℝ)*v 4) = 0 ∧
    ((-9:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have gap4_2 : v 4-v 2 ≠ 0 := sub_ne_zero.mpr (distinct 4 (by decide) 2 (by decide) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 4-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 4-v 4) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 4-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 2-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 4) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 4-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 3-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 1-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 0-v 1) (v 2+v 2-v 3) (v 2+v 4-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 2-v 3) (v 2+v 3-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 3) (v 2+v 1-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 4-v 2) (v 2+v 3-v 1)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 4-v 2) (v 2+v 1-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 3)=0 at m18
  simp only [cofactor,zero] at m18
  have m20 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 2-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 4) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 4-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 4) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 3-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 1-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 4-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 3-v 1)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 1-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 1+v 3-v 4) (v 2+v 1-v 5) (v 2+v 4-v 2) (v 2+v 3-v 1)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 5) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 4-v 2) (v 2+v 1-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 2) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 3-v 4) (v 2+v 2-v 3) (v 2+v 4-v 2)=0 at m31
  unfold cofactor at m31
  have m33 := minor real 1 2 3 4 5 8
  change cofactor (v 0+v 3-v 2) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 3-v 4) (v 2+v 2-v 3) (v 2+v 1-v 4)=0 at m33
  unfold cofactor at m33
  have m34 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 3+v 0-v 2) (v 3+v 1-v 2) (v 3+v 3-v 8)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 3+v 0-v 2) (v 3+v 1-v 2) (v 3+v 2-v 1)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 3+v 0-v 2) (v 3+v 1-v 2) (v 3+v 4-v 1)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 2) (v 3+v 1-v 2) (v 3+v 3-v 3)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 2) (v 3+v 1-v 2) (v 3+v 1-v 4)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 3+v 0-v 2) (v 3+v 2-v 4) (v 3+v 3-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 4-v 4) (v 3+v 0-v 2) (v 3+v 2-v 4) (v 3+v 4-v 1)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 2-v 1)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 4) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 4-v 1)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 4) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 3-v 3)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 1-v 4)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 3+v 0-v 2) (v 3+v 2-v 1) (v 3+v 4-v 1)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 3+v 0-v 2) (v 3+v 2-v 1) (v 3+v 3-v 3)=0 at m46
  simp only [cofactor,zero] at m46
  have m48 := minor real 1 3 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 2-v 3) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 2-v 1)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 3 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 2+v 0-v 1) (v 2+v 2-v 3) (v 2+v 4-v 2) (v 3+v 0-v 2) (v 3+v 2-v 1) (v 3+v 4-v 1)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 1 3 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 4) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 3) (v 2+v 0-v 4) (v 2+v 2-v 3) (v 2+v 2-v 8)=0 at m50
  simp only [cofactor,zero] at m50
  have c1 : ((-4:ℝ)*v 0 + (13:ℝ)*v 1) = 0 := by
    have vanishes : (72:ℝ)*(((-4:ℝ)*v 0 + (13:ℝ)*v 1)*v 0*(v 4-v 2)) = 0 := by
      linear_combination (926:ℝ)*m0 + (2435:ℝ)*m1 + (544:ℝ)*m2 + (-859:ℝ)*m3 + (-3048:ℝ)*m4 + (-378:ℝ)*m5 + (-303:ℝ)*m6 + (9:ℝ)*m7 + (-2309:ℝ)*m8 + (2765:ℝ)*m9 + (126:ℝ)*m10 + (-1324:ℝ)*m11 + (-519:ℝ)*m12 + (468:ℝ)*m13 + (5:ℝ)*m14 + (-48:ℝ)*m15 + (-1037:ℝ)*m16 + (-4384:ℝ)*m17 + (-108:ℝ)*m18 + (850:ℝ)*m20 + (-2483:ℝ)*m21 + (1973:ℝ)*m22 + (-7168:ℝ)*m23 + (-5474:ℝ)*m24 + (-531:ℝ)*m25 + (-108:ℝ)*m26 + (-2168:ℝ)*m27 + (-108:ℝ)*m28 + (1550:ℝ)*m29 + (629:ℝ)*m30 + (630:ℝ)*m31 + (348:ℝ)*m33 + (1219:ℝ)*m34 + (-232:ℝ)*m35 + (-164:ℝ)*m36 + (-74:ℝ)*m37 + (-110:ℝ)*m38 + (-82:ℝ)*m39 + (922:ℝ)*m40 + (506:ℝ)*m41 + (-868:ℝ)*m42 + (1284:ℝ)*m43 + (998:ℝ)*m44 + (192:ℝ)*m45 + (-444:ℝ)*m46 + (48:ℝ)*m48 + (-840:ℝ)*m49 + (-324:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) gap4_2)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (13:ℝ)*v 2) = 0 := by
    have vanishes : (6:ℝ)*(((-7:ℝ)*v 0 + (13:ℝ)*v 2)*v 0*(v 4-v 2)) = 0 := by
      linear_combination (128:ℝ)*m0 + (19:ℝ)*m1 + (-289:ℝ)*m2 + (265:ℝ)*m3 + (238:ℝ)*m4 + (-476:ℝ)*m5 + (46:ℝ)*m6 + (33:ℝ)*m7 + (560:ℝ)*m8 + (-578:ℝ)*m9 + (-32:ℝ)*m10 + (432:ℝ)*m11 + (8:ℝ)*m12 + (-65:ℝ)*m13 + (118:ℝ)*m14 + (-20:ℝ)*m15 + (-15:ℝ)*m16 + (613:ℝ)*m17 + (7:ℝ)*m18 + (-298:ℝ)*m20 + (65:ℝ)*m21 + (28:ℝ)*m22 + (844:ℝ)*m23 + (902:ℝ)*m24 + (-10:ℝ)*m25 + (7:ℝ)*m26 + (89:ℝ)*m27 + (7:ℝ)*m28 + (11:ℝ)*m29 + (-519:ℝ)*m30 + (48:ℝ)*m31 + (-24:ℝ)*m33 + (-310:ℝ)*m34 + (-62:ℝ)*m35 + (326:ℝ)*m36 + (-46:ℝ)*m37 + (-22:ℝ)*m38 + (280:ℝ)*m39 + (-346:ℝ)*m40 + (-8:ℝ)*m41 + (-2:ℝ)*m42 + (-102:ℝ)*m43 + (-50:ℝ)*m44 + (-24:ℝ)*m45 + (36:ℝ)*m46 + (-6:ℝ)*m48 + (66:ℝ)*m49 + (21:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) gap4_2)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (13:ℝ)*v 3) = 0 := by
    have vanishes : (36:ℝ)*(((-3:ℝ)*v 0 + (13:ℝ)*v 3)*v 0*(v 4-v 2)) = 0 := by
      linear_combination (578:ℝ)*m0 + (2075:ℝ)*m1 + (724:ℝ)*m2 + (-1003:ℝ)*m3 + (-2820:ℝ)*m4 + (102:ℝ)*m5 + (-255:ℝ)*m6 + (-99:ℝ)*m7 + (-2525:ℝ)*m8 + (2657:ℝ)*m9 + (174:ℝ)*m10 + (-1192:ℝ)*m11 + (-531:ℝ)*m12 + (390:ℝ)*m13 + (23:ℝ)*m14 + (-18:ℝ)*m15 + (-1151:ℝ)*m16 + (-4348:ℝ)*m17 + (-60:ℝ)*m18 + (1102:ℝ)*m20 + (-2015:ℝ)*m21 + (1541:ℝ)*m22 + (-6952:ℝ)*m23 + (-5618:ℝ)*m24 + (-399:ℝ)*m25 + (-60:ℝ)*m26 + (-1736:ℝ)*m27 + (-60:ℝ)*m28 + (1202:ℝ)*m29 + (1193:ℝ)*m30 + (558:ℝ)*m31 + (384:ℝ)*m33 + (1255:ℝ)*m34 + (56:ℝ)*m35 + (-848:ℝ)*m36 + (34:ℝ)*m37 + (-38:ℝ)*m38 + (-658:ℝ)*m39 + (1246:ℝ)*m40 + (362:ℝ)*m41 + (-436:ℝ)*m42 + (852:ℝ)*m43 + (566:ℝ)*m44 + (228:ℝ)*m45 + (-264:ℝ)*m46 + (-60:ℝ)*m48 + (-588:ℝ)*m49 + (-180:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) gap4_2)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (13:ℝ)*v 4) = 0 := by
    have vanishes : (24:ℝ)*(((-1:ℝ)*v 0 + (13:ℝ)*v 4)*v 0*(v 4-v 2)) = 0 := by
      linear_combination (634:ℝ)*m0 + (1543:ℝ)*m1 + (184:ℝ)*m2 + (-363:ℝ)*m3 + (-1736:ℝ)*m4 + (-610:ℝ)*m5 + (-139:ℝ)*m6 + (17:ℝ)*m7 + (-1201:ℝ)*m8 + (1369:ℝ)*m9 + (-74:ℝ)*m10 + (-392:ℝ)*m11 + (-339:ℝ)*m12 + (208:ℝ)*m13 + (125:ℝ)*m14 + (100:ℝ)*m15 + (-705:ℝ)*m16 + (-2428:ℝ)*m17 + (-48:ℝ)*m18 + (346:ℝ)*m20 + (-1495:ℝ)*m21 + (1225:ℝ)*m22 + (-4064:ℝ)*m23 + (-2950:ℝ)*m24 + (-327:ℝ)*m25 + (-48:ℝ)*m26 + (-1264:ℝ)*m27 + (-48:ℝ)*m28 + (946:ℝ)*m29 + (73:ℝ)*m30 + (462:ℝ)*m31 + (276:ℝ)*m33 + (575:ℝ)*m34 + (-80:ℝ)*m35 + (-148:ℝ)*m36 + (-82:ℝ)*m37 + (-46:ℝ)*m38 + (-74:ℝ)*m39 + (482:ℝ)*m40 + (274:ℝ)*m41 + (-380:ℝ)*m42 + (588:ℝ)*m43 + (406:ℝ)*m44 + (120:ℝ)*m45 + (-180:ℝ)*m46 + (-48:ℝ)*m48 + (-408:ℝ)*m49 + (-144:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) gap4_2)) vanishes
  have c5 : ((-9:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
    have vanishes : (36:ℝ)*(((-9:ℝ)*v 0 + (13:ℝ)*v 5)*v 0*(v 4-v 2)) = 0 := by
      linear_combination (746:ℝ)*m0 + (947:ℝ)*m1 + (-818:ℝ)*m2 + (761:ℝ)*m3 + (-114:ℝ)*m4 + (-1956:ℝ)*m5 + (171:ℝ)*m6 + (93:ℝ)*m7 + (1447:ℝ)*m8 + (-1207:ℝ)*m9 + (54:ℝ)*m10 + (1208:ℝ)*m11 + (45:ℝ)*m12 + (485:ℝ)*m14 + (24:ℝ)*m15 + (-125:ℝ)*m16 + (1100:ℝ)*m17 + (-24:ℝ)*m18 + (-854:ℝ)*m20 + (-455:ℝ)*m21 + (593:ℝ)*m22 + (1244:ℝ)*m23 + (1918:ℝ)*m24 + (-183:ℝ)*m25 + (-24:ℝ)*m26 + (-320:ℝ)*m27 + (-24:ℝ)*m28 + (434:ℝ)*m29 + (-1699:ℝ)*m30 + (270:ℝ)*m31 + (60:ℝ)*m33 + (-785:ℝ)*m34 + (-352:ℝ)*m35 + (1252:ℝ)*m36 + (-314:ℝ)*m37 + (-62:ℝ)*m38 + (1094:ℝ)*m39 + (-1046:ℝ)*m40 + (98:ℝ)*m41 + (-268:ℝ)*m42 + (60:ℝ)*m43 + (86:ℝ)*m44 + (-96:ℝ)*m45 + (-12:ℝ)*m46 + (-24:ℝ)*m48 + (-48:ℝ)*m49 + (-72:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) gap4_2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram489
#print axioms Erdos132.NineIntegralGram489.spectrum
