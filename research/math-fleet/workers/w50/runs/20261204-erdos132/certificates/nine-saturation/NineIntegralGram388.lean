import NineGramPencil

namespace Erdos132.NineIntegralGram388
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 388. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6924ea5548945138aab5ab1b488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (8:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (4:ℝ)*v 3) = 0 ∧
    ((1:ℝ)*v 0 + (-3:ℝ)*v 1 + (4:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1 + (4:ℝ)*v 5) = 0 ∧
    ((13:ℝ)*v 0^2 + (-38:ℝ)*v 0*v 1 + (13:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 3-v 2)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 3-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 4-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 5-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 5-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 4-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 5-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 3-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 4-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 5-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 3-v 4) (v 2+v 4-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 3-v 4) (v 2+v 5-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 5-v 2) (v 1+v 0-v 2) (v 1+v 4-v 2) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 4-v 4) (v 2+v 5-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 5-v 4) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 5-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 2-v 2) (v 2+v 3-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 1-v 4) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 2+v 1-v 4) (v 2+v 2-v 2) (v 2+v 4-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 5) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 5-v 4) (v 2+v 1-v 4) (v 2+v 2-v 2) (v 2+v 5-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 4) (v 2+v 1-v 4) (v 2+v 3-v 2) (v 2+v 3-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 5) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 1-v 4) (v 2+v 3-v 2) (v 2+v 4-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 5) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 5-v 4) (v 2+v 1-v 4) (v 2+v 3-v 2) (v 2+v 5-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 1-v 4) (v 2+v 3-v 4) (v 2+v 4-v 4)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 5-v 4) (v 2+v 1-v 4) (v 2+v 3-v 4) (v 2+v 5-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 5) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 5-v 4) (v 2+v 1-v 4) (v 2+v 4-v 4) (v 2+v 5-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 2)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 5-v 2) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 1+v 5-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 5-v 2)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 4 7 8
  change cofactor (v 0+v 2-v 5) (v 0+v 4-v 5) (v 0+v 5-v 2) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 1+v 5-v 4) (v 2+v 2-v 2) (v 2+v 4-v 4) (v 2+v 5-v 2)=0 at m39
  unfold cofactor at m39
  have m40 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m40
  simp only [cofactor,zero] at m40
  have m42 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 3-v 2)=0 at m42
  simp only [cofactor,zero] at m42
  have m44 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m46 := minor real 1 2 7 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 4+v 0-v 5) (v 4+v 1-v 2) (v 4+v 4-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m49 := minor real 2 3 4 2 3 4
  change cofactor (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c2 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (8:ℝ)*v 2) = 0 := by
    have vanishes : (144:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (8:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (204:ℝ)*m0 + (1186:ℝ)*m1 + (1250:ℝ)*m2 + (3072:ℝ)*m3 + (-2334:ℝ)*m4 + (-3582:ℝ)*m5 + (-399:ℝ)*m6 + (-4794:ℝ)*m7 + (4695:ℝ)*m8 + (2403:ℝ)*m9 + (-1725:ℝ)*m10 + (2271:ℝ)*m11 + (-4253:ℝ)*m12 + (368:ℝ)*m13 + (1789:ℝ)*m14 + (2372:ℝ)*m15 + (-1472:ℝ)*m16 + (-1405:ℝ)*m17 + (939:ℝ)*m18 + (5499:ℝ)*m19 + (-432:ℝ)*m20 + (-793:ℝ)*m21 + (3124:ℝ)*m22 + (-3960:ℝ)*m23 + (-174:ℝ)*m24 + (1803:ℝ)*m25 + (-622:ℝ)*m26 + (7055:ℝ)*m27 + (-2592:ℝ)*m28 + (-5388:ℝ)*m29 + (-4922:ℝ)*m30 + (2940:ℝ)*m31 + (5484:ℝ)*m32 + (-18:ℝ)*m33 + (-2199:ℝ)*m34 + (-192:ℝ)*m35 + (-1436:ℝ)*m36 + (-846:ℝ)*m37 + (-228:ℝ)*m38 + (-48:ℝ)*m39 + (-312:ℝ)*m40 + (192:ℝ)*m42 + (-180:ℝ)*m44 + (216:ℝ)*m46 + (252:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (48:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (4:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (-12:ℝ)*m0 + (-82:ℝ)*m1 + (478:ℝ)*m2 + (-48:ℝ)*m3 + (-210:ℝ)*m4 + (-114:ℝ)*m5 + (63:ℝ)*m6 + (42:ℝ)*m7 + (-39:ℝ)*m8 + (-3:ℝ)*m9 + (-51:ℝ)*m10 + (-111:ℝ)*m11 + (-115:ℝ)*m12 + (160:ℝ)*m13 + (83:ℝ)*m14 + (460:ℝ)*m15 + (-16:ℝ)*m16 + (-83:ℝ)*m17 + (117:ℝ)*m18 + (117:ℝ)*m19 + (48:ℝ)*m20 + (25:ℝ)*m21 + (-4:ℝ)*m22 + (-216:ℝ)*m23 + (78:ℝ)*m24 + (117:ℝ)*m25 + (94:ℝ)*m26 + (193:ℝ)*m27 + (-240:ℝ)*m28 + (12:ℝ)*m29 + (-358:ℝ)*m30 + (84:ℝ)*m31 + (-12:ℝ)*m32 + (-78:ℝ)*m33 + (-201:ℝ)*m34 + (-52:ℝ)*m36 + (-114:ℝ)*m37 + (-60:ℝ)*m38 + (48:ℝ)*m39 + (24:ℝ)*m40 + (-12:ℝ)*m44 + (-24:ℝ)*m46 + (36:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((1:ℝ)*v 0 + (-3:ℝ)*v 1 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (144:ℝ)*(((1:ℝ)*v 0 + (-3:ℝ)*v 1 + (4:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (132:ℝ)*m0 + (598:ℝ)*m1 + (-970:ℝ)*m2 + (1056:ℝ)*m3 + (-138:ℝ)*m4 + (-810:ℝ)*m5 + (-213:ℝ)*m6 + (-1230:ℝ)*m7 + (1245:ℝ)*m8 + (609:ℝ)*m9 + (-159:ℝ)*m10 + (693:ℝ)*m11 + (-383:ℝ)*m12 + (-352:ℝ)*m13 + (31:ℝ)*m14 + (-916:ℝ)*m15 + (-176:ℝ)*m16 + (-223:ℝ)*m17 + (-39:ℝ)*m18 + (1161:ℝ)*m19 + (-144:ℝ)*m20 + (-355:ℝ)*m21 + (748:ℝ)*m22 + (-408:ℝ)*m23 + (-138:ℝ)*m24 + (153:ℝ)*m25 + (-586:ℝ)*m26 + (965:ℝ)*m27 + (144:ℝ)*m28 + (-1332:ℝ)*m29 + (130:ℝ)*m30 + (132:ℝ)*m31 + (1140:ℝ)*m32 + (234:ℝ)*m33 + (-189:ℝ)*m34 + (96:ℝ)*m35 + (-116:ℝ)*m36 + (198:ℝ)*m37 + (-12:ℝ)*m38 + (-336:ℝ)*m39 + (-168:ℝ)*m40 + (192:ℝ)*m42 + (-252:ℝ)*m44 + (72:ℝ)*m46 + (180:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (16:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1 + (4:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (-12:ℝ)*m0 + (-2:ℝ)*m1 + (206:ℝ)*m2 + (48:ℝ)*m3 + (-130:ℝ)*m4 + (-98:ℝ)*m5 + (7:ℝ)*m6 + (-118:ℝ)*m7 + (161:ℝ)*m8 + (37:ℝ)*m9 + (-107:ℝ)*m10 + (89:ℝ)*m11 + (-171:ℝ)*m12 + (48:ℝ)*m13 + (43:ℝ)*m14 + (204:ℝ)*m15 + (21:ℝ)*m17 + (61:ℝ)*m18 + (189:ℝ)*m19 + (-16:ℝ)*m20 + (-15:ℝ)*m21 + (108:ℝ)*m22 + (-200:ℝ)*m23 + (14:ℝ)*m24 + (93:ℝ)*m25 + (-2:ℝ)*m26 + (297:ℝ)*m27 + (-160:ℝ)*m28 + (-132:ℝ)*m29 + (-310:ℝ)*m30 + (132:ℝ)*m31 + (164:ℝ)*m32 + (-46:ℝ)*m33 + (-113:ℝ)*m34 + (-32:ℝ)*m35 + (-52:ℝ)*m36 + (-66:ℝ)*m37 + (-28:ℝ)*m38 + (48:ℝ)*m39 + (-8:ℝ)*m40 + (20:ℝ)*m44 + (8:ℝ)*m46 + (4:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c1 : ((13:ℝ)*v 0^2 + (-38:ℝ)*v 0*v 1 + (13:ℝ)*v 1^2) = 0 := by
    have vanishes : (24:ℝ)*(((13:ℝ)*v 0^2 + (-38:ℝ)*v 0*v 1 + (13:ℝ)*v 1^2)*v 2) = 0 := by
      linear_combination (270:ℝ)*m0 + (9:ℝ)*m1 + (-2118:ℝ)*m2 + (-453:ℝ)*m3 + (1473:ℝ)*m4 + (1017:ℝ)*m5 + (142:ℝ)*m6 + (1911:ℝ)*m7 + (-1346:ℝ)*m8 + (-947:ℝ)*m9 + (708:ℝ)*m10 + (-416:ℝ)*m11 + (2414:ℝ)*m12 + (-989:ℝ)*m13 + (-1182:ℝ)*m14 + (-2551:ℝ)*m15 + (533:ℝ)*m16 + (1158:ℝ)*m17 + (-499:ℝ)*m18 + (-1506:ℝ)*m19 + (-336:ℝ)*m20 + (23:ℝ)*m21 + (-1435:ℝ)*m22 + (2227:ℝ)*m23 + (-60:ℝ)*m24 + (-1223:ℝ)*m25 + (331:ℝ)*m26 + (-3324:ℝ)*m27 + (1485:ℝ)*m28 + (1846:ℝ)*m29 + (3370:ℝ)*m30 + (-1521:ℝ)*m31 + (-2200:ℝ)*m32 + (156:ℝ)*m33 + (1061:ℝ)*m34 + (96:ℝ)*m35 + (597:ℝ)*m36 + (978:ℝ)*m37 + (102:ℝ)*m38 + (-360:ℝ)*m39 + (-186:ℝ)*m40 + (48:ℝ)*m42 + (-72:ℝ)*m46 + (78:ℝ)*m47 + (78:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero bad nz2)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram388
#print axioms Erdos132.NineIntegralGram388.spectrum
