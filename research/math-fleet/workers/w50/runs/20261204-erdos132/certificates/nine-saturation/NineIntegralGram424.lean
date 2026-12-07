import NineGramPencil

namespace Erdos132.NineIntegralGram424
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 424. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x321921804b64165b0864a301688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (2:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (2:ℝ)*v 4) = 0 ∧
    ((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (1:ℝ)*v 5) = 0 ∧
    ((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 1-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 0-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 4-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 1-v 0)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 1-v 5)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 0-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 4-v 0) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 4-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 1-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 0-v 5) (v 1+v 4-v 0) (v 2+v 0-v 1) (v 2+v 0-v 5) (v 2+v 4-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 1) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 4-v 0) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 4-v 4) (v 2+v 1-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m14 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 1-v 4) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 1-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 0-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 4-v 0) (v 2+v 1-v 5) (v 2+v 3-v 4) (v 2+v 4-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m20 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 3-v 8)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 1-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 0-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 4-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 1-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 5) (v 3+v 0-v 1) (v 3+v 2-v 4) (v 3+v 3-v 8)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 2-v 4) (v 3+v 1-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 0-v 5) (v 3+v 0-v 1) (v 3+v 2-v 4) (v 3+v 0-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 1-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 0-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 4-v 0) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 4-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 1-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 4) (v 1+v 0-v 5) (v 3+v 0-v 1) (v 3+v 1-v 0) (v 3+v 0-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 1-v 4) (v 1+v 4-v 0) (v 3+v 0-v 1) (v 3+v 1-v 0) (v 3+v 4-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 4) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 1-v 0) (v 3+v 1-v 4)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 0-v 5) (v 1+v 4-v 0) (v 3+v 0-v 1) (v 3+v 0-v 4) (v 3+v 4-v 1)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 0-v 5) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 0-v 4) (v 3+v 1-v 4)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 1) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 4-v 0) (v 1+v 1-v 4) (v 3+v 0-v 1) (v 3+v 4-v 1) (v 3+v 1-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 5) (v 3+v 1-v 5) (v 3+v 2-v 4) (v 3+v 3-v 8)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 4) (v 3+v 1-v 5) (v 3+v 2-v 4) (v 3+v 1-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 0-v 5) (v 3+v 1-v 5) (v 3+v 2-v 4) (v 3+v 0-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 0) (v 3+v 1-v 5) (v 3+v 2-v 4) (v 3+v 4-v 1)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 4) (v 3+v 1-v 5) (v 3+v 2-v 4) (v 3+v 1-v 4)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 1-v 4) (v 3+v 1-v 5) (v 3+v 3-v 8) (v 3+v 1-v 0)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 3+v 1-v 5) (v 3+v 3-v 8) (v 3+v 0-v 4)=0 at m44
  simp only [cofactor,zero] at m44
  have m46 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 1-v 0) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 1-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 4 5 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 0-v 4)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 4 5 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 1) (v 3+v 0-v 1) (v 3+v 0-v 4) (v 3+v 4-v 1) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 4-v 4)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 4 6 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 0-v 4) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 0+v 0-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c2 : ((-3:ℝ)*v 0 + (2:ℝ)*v 2) = 0 := by
    have vanishes : (1032:ℝ)*(((-3:ℝ)*v 0 + (2:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-63935:ℝ)*m0 + (-32700:ℝ)*m1 + (-47416:ℝ)*m2 + (144344:ℝ)*m3 + (66900:ℝ)*m4 + (43464:ℝ)*m5 + (13860:ℝ)*m6 + (48634:ℝ)*m7 + (396:ℝ)*m8 + (32352:ℝ)*m9 + (2028:ℝ)*m10 + (-7116:ℝ)*m11 + (81148:ℝ)*m12 + (17958:ℝ)*m14 + (43270:ℝ)*m15 + (43716:ℝ)*m16 + (-37176:ℝ)*m20 + (68994:ℝ)*m21 + (13116:ℝ)*m22 + (13488:ℝ)*m23 + (-336:ℝ)*m24 + (12600:ℝ)*m25 + (-38580:ℝ)*m26 + (-25014:ℝ)*m27 + (-32850:ℝ)*m28 + (15366:ℝ)*m29 + (-12780:ℝ)*m30 + (-1032:ℝ)*m31 + (1032:ℝ)*m32 + (-2064:ℝ)*m33 + (6084:ℝ)*m35 + (396:ℝ)*m36 + (2592:ℝ)*m37 + (-8310:ℝ)*m38 + (8310:ℝ)*m39 + (-11610:ℝ)*m40 + (-3300:ℝ)*m41 + (40416:ℝ)*m42 + (31818:ℝ)*m43 + (-28518:ℝ)*m44 + (-1032:ℝ)*m47 + (-1032:ℝ)*m48 + (-516:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1032:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (2064:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-74464:ℝ)*m0 + (-34096:ℝ)*m1 + (-53552:ℝ)*m2 + (162784:ℝ)*m3 + (79104:ℝ)*m4 + (51840:ℝ)*m5 + (14304:ℝ)*m6 + (57536:ℝ)*m7 + (-2304:ℝ)*m8 + (39936:ℝ)*m9 + (5088:ℝ)*m10 + (-13200:ℝ)*m11 + (91776:ℝ)*m12 + (21984:ℝ)*m14 + (48528:ℝ)*m15 + (51312:ℝ)*m16 + (-42360:ℝ)*m20 + (77616:ℝ)*m21 + (19008:ℝ)*m22 + (14592:ℝ)*m23 + (-4800:ℝ)*m24 + (14880:ℝ)*m25 + (-41040:ℝ)*m26 + (-31968:ℝ)*m27 + (-38352:ℝ)*m28 + (16800:ℝ)*m29 + (-16272:ℝ)*m30 + (4128:ℝ)*m31 + (2064:ℝ)*m32 + (-3096:ℝ)*m33 + (-1032:ℝ)*m34 + (13200:ℝ)*m35 + (-240:ℝ)*m36 + (3120:ℝ)*m37 + (-6816:ℝ)*m38 + (6816:ℝ)*m39 + (-14448:ℝ)*m40 + (-7632:ℝ)*m41 + (43680:ℝ)*m42 + (36288:ℝ)*m43 + (-28656:ℝ)*m44 + (-129:ℝ)*m46 + (-1548:ℝ)*m47 + (-1032:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2064:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (2:ℝ)*v 4) = 0 := by
    have vanishes : (1032:ℝ)*(((-1:ℝ)*v 0 + (2:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-32839:ℝ)*m0 + (-16756:ℝ)*m1 + (-25392:ℝ)*m2 + (74296:ℝ)*m3 + (34612:ℝ)*m4 + (23480:ℝ)*m5 + (7584:ℝ)*m6 + (24978:ℝ)*m7 + (-3012:ℝ)*m8 + (18840:ℝ)*m9 + (4652:ℝ)*m10 + (-7764:ℝ)*m11 + (41116:ℝ)*m12 + (7734:ℝ)*m14 + (23590:ℝ)*m15 + (23940:ℝ)*m16 + (-17940:ℝ)*m20 + (34806:ℝ)*m21 + (6660:ℝ)*m22 + (4800:ℝ)*m23 + (-384:ℝ)*m24 + (6660:ℝ)*m25 + (-19176:ℝ)*m26 + (-13734:ℝ)*m27 + (-17898:ℝ)*m28 + (9342:ℝ)*m29 + (-7824:ℝ)*m30 + (3612:ℝ)*m31 + (-1548:ℝ)*m33 + (-1548:ℝ)*m34 + (7764:ℝ)*m35 + (-3012:ℝ)*m36 + (-576:ℝ)*m37 + (-3342:ℝ)*m38 + (3342:ℝ)*m39 + (-6450:ℝ)*m40 + (-3108:ℝ)*m41 + (20832:ℝ)*m42 + (16866:ℝ)*m43 + (-13758:ℝ)*m44 + (-129:ℝ)*m46 + (-516:ℝ)*m47 + (516:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1032:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (1032:ℝ)*(((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-11693:ℝ)*m0 + (-6116:ℝ)*m1 + (-9088:ℝ)*m2 + (26936:ℝ)*m3 + (12036:ℝ)*m4 + (7800:ℝ)*m5 + (2802:ℝ)*m6 + (7762:ℝ)*m7 + (-60:ℝ)*m8 + (6372:ℝ)*m9 + (756:ℝ)*m10 + (-1752:ℝ)*m11 + (15204:ℝ)*m12 + (2658:ℝ)*m14 + (8778:ℝ)*m15 + (8700:ℝ)*m16 + (-7494:ℝ)*m20 + (13212:ℝ)*m21 + (1656:ℝ)*m22 + (2616:ℝ)*m23 + (864:ℝ)*m24 + (1914:ℝ)*m25 + (-6906:ℝ)*m26 + (-4122:ℝ)*m27 + (-6234:ℝ)*m28 + (2394:ℝ)*m29 + (-3036:ℝ)*m30 + (-516:ℝ)*m31 + (1236:ℝ)*m35 + (-1092:ℝ)*m36 + (264:ℝ)*m37 + (-1446:ℝ)*m38 + (1446:ℝ)*m39 + (-2322:ℝ)*m40 + (-876:ℝ)*m41 + (7824:ℝ)*m42 + (6234:ℝ)*m43 + (-5358:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1032:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c1 : ((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2) = 0 := by
    have vanishes : (1032:ℝ)*(((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (4:ℝ)*v 1^2)*v 0) = 0 := by
      linear_combination (-26737:ℝ)*m0 + (-10436:ℝ)*m1 + (-17288:ℝ)*m2 + (54664:ℝ)*m3 + (29916:ℝ)*m4 + (19272:ℝ)*m5 + (2988:ℝ)*m6 + (22598:ℝ)*m7 + (852:ℝ)*m8 + (13440:ℝ)*m9 + (-828:ℝ)*m10 + (-3708:ℝ)*m11 + (30820:ℝ)*m12 + (10554:ℝ)*m14 + (14122:ℝ)*m15 + (16812:ℝ)*m16 + (-15000:ℝ)*m20 + (25446:ℝ)*m21 + (10644:ℝ)*m22 + (6816:ℝ)*m23 + (-5664:ℝ)*m24 + (6000:ℝ)*m25 + (-13236:ℝ)*m26 + (-13914:ℝ)*m27 + (-12510:ℝ)*m28 + (4602:ℝ)*m29 + (-4980:ℝ)*m30 + (1032:ℝ)*m31 + (1032:ℝ)*m32 + (-2064:ℝ)*m33 + (3708:ℝ)*m35 + (2916:ℝ)*m36 + (3888:ℝ)*m37 + (-1242:ℝ)*m38 + (1242:ℝ)*m39 + (-4902:ℝ)*m40 + (-3660:ℝ)*m41 + (13152:ℝ)*m42 + (11478:ℝ)*m43 + (-7818:ℝ)*m44 + (-1032:ℝ)*m47 + (-1032:ℝ)*m48 + (-516:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1032:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram424
#print axioms Erdos132.NineIntegralGram424.spectrum
