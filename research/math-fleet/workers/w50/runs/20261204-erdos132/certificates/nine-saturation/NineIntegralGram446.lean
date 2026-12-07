import NineGramPencil

namespace Erdos132.NineIntegralGram446
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 446. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6dc6dc763b0b94ca6c64aa61688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-13:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 4-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 1-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 5-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 5-v 3) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 5-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 4-v 5) (v 2+v 1-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 1-v 4) (v 1+v 5-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 5-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 1-v 4) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 5-v 3) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 5-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 1-v 4) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 1-v 3)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 4) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 1-v 4) (v 2+v 1-v 5) (v 2+v 4-v 5) (v 2+v 1-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m21 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 3-v 1) (v 0+v 1-v 3) (v 0+v 1-v 5) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 1+v 1-v 4) (v 2+v 3-v 1) (v 2+v 1-v 4) (v 2+v 1-v 3)=0 at m21
  unfold cofactor at m21
  have m22 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 3-v 1) (v 0+v 4-v 4) (v 0+v 1-v 5) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 1+v 1-v 4) (v 2+v 3-v 1) (v 2+v 4-v 5) (v 2+v 1-v 3)=0 at m22
  unfold cofactor at m22
  have m23 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 3-v 8)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 1-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 4-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 1-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 5-v 3)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 3+v 0-v 1) (v 3+v 2-v 1) (v 3+v 3-v 8)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 3+v 0-v 1) (v 3+v 2-v 1) (v 3+v 1-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 1-v 1) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 1-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 4-v 3)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 1-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 5-v 3) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 5-v 3)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 4-v 5) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 4-v 3)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 1-v 4)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 5-v 3) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 5-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 1-v 5) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 4-v 3) (v 3+v 1-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 4-v 5) (v 1+v 5-v 3) (v 3+v 0-v 1) (v 3+v 4-v 3) (v 3+v 5-v 3)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 1-v 4) (v 1+v 5-v 3) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 5-v 3)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 3+v 1-v 4) (v 3+v 2-v 1) (v 3+v 3-v 8)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 3+v 1-v 4) (v 3+v 2-v 1) (v 3+v 1-v 5)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 3+v 1-v 4) (v 3+v 2-v 1) (v 3+v 4-v 3)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 4) (v 3+v 1-v 4) (v 3+v 2-v 1) (v 3+v 1-v 4)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 5-v 3) (v 3+v 1-v 4) (v 3+v 2-v 1) (v 3+v 5-v 3)=0 at m44
  simp only [cofactor,zero] at m44
  have m47 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 1-v 5) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 1-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have c1 : ((-7:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (384:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-443:ℝ)*m0 + (1006:ℝ)*m1 + (-617:ℝ)*m2 + (-327:ℝ)*m3 + (-358:ℝ)*m4 + (1334:ℝ)*m5 + (5680:ℝ)*m6 + (2416:ℝ)*m7 + (-4745:ℝ)*m8 + (-5855:ℝ)*m9 + (553:ℝ)*m10 + (285:ℝ)*m11 + (-1632:ℝ)*m12 + (2366:ℝ)*m13 + (-880:ℝ)*m14 + (-2078:ℝ)*m15 + (-3128:ℝ)*m16 + (4816:ℝ)*m17 + (3202:ℝ)*m18 + (-2366:ℝ)*m19 + (-5568:ℝ)*m21 + (-5568:ℝ)*m22 + (-1174:ℝ)*m23 + (-373:ℝ)*m24 + (717:ℝ)*m25 + (-606:ℝ)*m26 + (3304:ℝ)*m27 + (498:ℝ)*m28 + (-346:ℝ)*m29 + (-1328:ℝ)*m30 + (248:ℝ)*m31 + (-942:ℝ)*m32 + (1062:ℝ)*m33 + (-1835:ℝ)*m34 + (1215:ℝ)*m35 + (-2410:ℝ)*m36 + (744:ℝ)*m37 + (-2213:ℝ)*m38 + (-285:ℝ)*m39 + (-196:ℝ)*m40 + (260:ℝ)*m41 + (-250:ℝ)*m42 + (392:ℝ)*m43 + (382:ℝ)*m44 + (192:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (384:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-13:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (192:ℝ)*(((-13:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-2059:ℝ)*m0 + (1406:ℝ)*m1 + (2111:ℝ)*m2 + (705:ℝ)*m3 + (-1406:ℝ)*m4 + (1870:ℝ)*m5 + (17360:ℝ)*m6 + (-544:ℝ)*m7 + (-14497:ℝ)*m8 + (-19543:ℝ)*m9 + (-1759:ℝ)*m10 + (1173:ℝ)*m11 + (-4416:ℝ)*m12 + (7966:ℝ)*m13 + (-3584:ℝ)*m14 + (-4366:ℝ)*m15 + (-10552:ℝ)*m16 + (14336:ℝ)*m17 + (7202:ℝ)*m18 + (-7966:ℝ)*m19 + (-15168:ℝ)*m21 + (-15168:ℝ)*m22 + (-1238:ℝ)*m23 + (-2525:ℝ)*m24 + (-123:ℝ)*m25 + (-3822:ℝ)*m26 + (9800:ℝ)*m27 + (-174:ℝ)*m28 + (742:ℝ)*m29 + (-5008:ℝ)*m30 + (472:ℝ)*m31 + (-2190:ℝ)*m32 + (4230:ℝ)*m33 + (-3475:ℝ)*m34 + (4023:ℝ)*m35 + (-8426:ℝ)*m36 + (2280:ℝ)*m37 + (-7741:ℝ)*m38 + (-1173:ℝ)*m39 + (-1028:ℝ)*m40 + (676:ℝ)*m41 + (1078:ℝ)*m42 + (2056:ℝ)*m43 + (302:ℝ)*m44 + (-624:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (384:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (2485:ℝ)*m0 + (910:ℝ)*m1 + (-5177:ℝ)*m2 + (-1335:ℝ)*m3 + (1466:ℝ)*m4 + (-298:ℝ)*m5 + (-6800:ℝ)*m6 + (4336:ℝ)*m7 + (5959:ℝ)*m8 + (10321:ℝ)*m9 + (3769:ℝ)*m10 + (-723:ℝ)*m11 + (-480:ℝ)*m12 + (-5026:ℝ)*m13 + (80:ℝ)*m14 + (-1598:ℝ)*m15 + (7432:ℝ)*m16 + (-7664:ℝ)*m17 + (-2078:ℝ)*m18 + (5026:ℝ)*m19 + (7104:ℝ)*m21 + (7104:ℝ)*m22 + (1226:ℝ)*m23 + (-133:ℝ)*m24 + (-291:ℝ)*m25 + (3138:ℝ)*m26 + (-5720:ℝ)*m27 + (210:ℝ)*m28 + (326:ℝ)*m29 + (2320:ℝ)*m30 + (56:ℝ)*m31 + (1362:ℝ)*m32 + (-2394:ℝ)*m33 + (805:ℝ)*m34 + (-2673:ℝ)*m35 + (5462:ℝ)*m36 + (-1560:ℝ)*m37 + (4747:ℝ)*m38 + (723:ℝ)*m39 + (764:ℝ)*m40 + (-1084:ℝ)*m41 + (-1882:ℝ)*m42 + (-1528:ℝ)*m43 + (1438:ℝ)*m44 + (768:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (384:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (192:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (425:ℝ)*m0 + (230:ℝ)*m1 + (-829:ℝ)*m2 + (-243:ℝ)*m3 + (274:ℝ)*m4 + (-290:ℝ)*m5 + (-1360:ℝ)*m6 + (848:ℝ)*m7 + (1331:ℝ)*m8 + (2021:ℝ)*m9 + (413:ℝ)*m10 + (-63:ℝ)*m11 + (96:ℝ)*m12 + (-938:ℝ)*m13 + (208:ℝ)*m14 + (-22:ℝ)*m15 + (1352:ℝ)*m16 + (-1456:ℝ)*m17 + (-406:ℝ)*m18 + (938:ℝ)*m19 + (1344:ℝ)*m21 + (1344:ℝ)*m22 + (82:ℝ)*m23 + (7:ℝ)*m24 + (-15:ℝ)*m25 + (522:ℝ)*m26 + (-856:ℝ)*m27 + (-6:ℝ)*m28 + (-2:ℝ)*m29 + (368:ℝ)*m30 + (-200:ℝ)*m31 + (138:ℝ)*m32 + (-498:ℝ)*m33 + (185:ℝ)*m34 + (-453:ℝ)*m35 + (862:ℝ)*m36 + (-312:ℝ)*m37 + (695:ℝ)*m38 + (63:ℝ)*m39 + (172:ℝ)*m40 + (-236:ℝ)*m41 + (-290:ℝ)*m42 + (-344:ℝ)*m43 + (182:ℝ)*m44 + (96:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
    have vanishes : (192:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (911:ℝ)*m0 + (1082:ℝ)*m1 + (-2371:ℝ)*m2 + (-861:ℝ)*m3 + (214:ℝ)*m4 + (250:ℝ)*m5 + (3968:ℝ)*m6 + (2048:ℝ)*m7 + (-2995:ℝ)*m8 + (-2965:ℝ)*m9 + (995:ℝ)*m10 + (255:ℝ)*m11 + (-2688:ℝ)*m12 + (730:ℝ)*m13 + (-1856:ℝ)*m14 + (-3178:ℝ)*m15 + (-616:ℝ)*m16 + (2240:ℝ)*m17 + (2342:ℝ)*m18 + (-730:ℝ)*m19 + (-3072:ℝ)*m21 + (-3072:ℝ)*m22 + (-50:ℝ)*m23 + (-1607:ℝ)*m24 + (-177:ℝ)*m25 + (-42:ℝ)*m26 + (1592:ℝ)*m27 + (-282:ℝ)*m28 + (418:ℝ)*m29 + (-688:ℝ)*m30 + (40:ℝ)*m31 + (-570:ℝ)*m32 + (450:ℝ)*m33 + (-1369:ℝ)*m34 + (405:ℝ)*m35 + (-974:ℝ)*m36 + (120:ℝ)*m37 + (-1207:ℝ)*m38 + (-255:ℝ)*m39 + (52:ℝ)*m40 + (-404:ℝ)*m41 + (-542:ℝ)*m42 + (-104:ℝ)*m43 + (842:ℝ)*m44 + (240:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram446
#print axioms Erdos132.NineIntegralGram446.spectrum
