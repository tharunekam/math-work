import NineGramPencil

namespace Erdos132.NineIntegralGram182
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 182. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6814c26d005545028aa5c6d0248 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 0)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 1-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 5) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 5) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 0-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 2-v 0)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 3-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 3-v 5) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 3-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 1) (v 1+v 2-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 0-v 1) (v 1+v 3-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 3-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 3-v 5) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 3-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 3-v 5) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 3-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 1-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 1-v 0) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 1-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 0-v 1)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 1) (v 0+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 2) (v 1+v 0-v 1)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 1) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 1+v 1-v 2) (v 1+v 2-v 0)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 1+v 1-v 2) (v 1+v 3-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 1-v 2) (v 1+v 3-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 1+v 2-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 1+v 3-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 1+v 3-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 3-v 2)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 1+v 3-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 1) (v 0+v 0-v 5) (v 1+v 1-v 1) (v 1+v 1-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 0-v 1)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 1) (v 0+v 3-v 1) (v 1+v 1-v 1) (v 1+v 1-v 0) (v 1+v 3-v 2) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 3-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 1-v 1) (v 1+v 1-v 0) (v 1+v 3-v 5) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 3-v 2)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 1+v 3-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 5) (v 0+v 3-v 2) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 1+v 3-v 2)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 1-v 1) (v 0+v 0-v 5) (v 0+v 2-v 2) (v 1+v 1-v 0) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 0)=0 at m40
  unfold cofactor at m40
  have m41 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 1-v 1) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 1+v 1-v 0) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 1-v 2) (v 1+v 0-v 1) (v 1+v 3-v 0)=0 at m41
  unfold cofactor at m41
  have m45 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 1-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 0-v 3)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 2-v 3)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 3-v 2)=0 at m48
  simp only [cofactor,zero] at m48
  have m51 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 2) (v 1+v 1-v 8)=0 at m51
  simp only [cofactor,zero] at m51
  have c1 : ((-7:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (4920:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (89811:ℝ)*m0 + (-20634:ℝ)*m1 + (-20634:ℝ)*m2 + (-128514:ℝ)*m3 + (102960:ℝ)*m4 + (-102960:ℝ)*m5 + (40837:ℝ)*m6 + (54469:ℝ)*m7 + (1885:ℝ)*m8 + (-26559:ℝ)*m9 + (26559:ℝ)*m10 + (71534:ℝ)*m11 + (-9446:ℝ)*m12 + (-15222:ℝ)*m13 + (-25656:ℝ)*m14 + (64520:ℝ)*m15 + (33630:ℝ)*m16 + (4149:ℝ)*m18 + (-25656:ℝ)*m19 + (-7071:ℝ)*m20 + (-133712:ℝ)*m21 + (-22258:ℝ)*m22 + (-3972:ℝ)*m23 + (-101701:ℝ)*m24 + (174292:ℝ)*m25 + (1806:ℝ)*m26 + (-183042:ℝ)*m27 + (69752:ℝ)*m28 + (-87146:ℝ)*m29 + (-115830:ℝ)*m30 + (162406:ℝ)*m31 + (-153760:ℝ)*m32 + (-223200:ℝ)*m33 + (69330:ℝ)*m34 + (110670:ℝ)*m35 + (-103687:ℝ)*m36 + (20422:ℝ)*m37 + (-93125:ℝ)*m38 + (76880:ℝ)*m39 + (-51312:ℝ)*m40 + (-51312:ℝ)*m41 + (2460:ℝ)*m45 + (-4920:ℝ)*m46 + (-2460:ℝ)*m47 + (-7380:ℝ)*m48 + (-4920:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4920:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (17220:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-88371:ℝ)*m0 + (30774:ℝ)*m1 + (30774:ℝ)*m2 + (97974:ℝ)*m3 + (-84420:ℝ)*m4 + (84420:ℝ)*m5 + (-37957:ℝ)*m6 + (-30889:ℝ)*m7 + (-19525:ℝ)*m8 + (26649:ℝ)*m9 + (-26649:ℝ)*m10 + (-57704:ℝ)*m11 + (10106:ℝ)*m12 + (13062:ℝ)*m13 + (17556:ℝ)*m14 + (-37190:ℝ)*m15 + (-30660:ℝ)*m16 + (441:ℝ)*m18 + (17556:ℝ)*m19 + (4011:ℝ)*m20 + (129092:ℝ)*m21 + (9598:ℝ)*m22 + (3612:ℝ)*m23 + (68281:ℝ)*m24 + (-139432:ℝ)*m25 + (16254:ℝ)*m26 + (137352:ℝ)*m27 + (-36842:ℝ)*m28 + (69716:ℝ)*m29 + (84210:ℝ)*m30 + (-123406:ℝ)*m31 + (144640:ℝ)*m32 + (164610:ℝ)*m33 + (-53760:ℝ)*m34 + (-93750:ℝ)*m35 + (70087:ℝ)*m36 + (-28582:ℝ)*m37 + (88475:ℝ)*m38 + (-72320:ℝ)*m39 + (35112:ℝ)*m40 + (35112:ℝ)*m41 + (8610:ℝ)*m45 + (-17220:ℝ)*m46 + (17220:ℝ)*m47 + (8610:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (17220:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (17220:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (250209:ℝ)*m0 + (-60126:ℝ)*m1 + (-60126:ℝ)*m2 + (-345726:ℝ)*m3 + (268380:ℝ)*m4 + (-268380:ℝ)*m5 + (120758:ℝ)*m6 + (145331:ℝ)*m7 + (-2965:ℝ)*m8 + (-72576:ℝ)*m9 + (72576:ℝ)*m10 + (194566:ℝ)*m11 + (-14599:ℝ)*m12 + (-46473:ℝ)*m13 + (-66864:ℝ)*m14 + (172510:ℝ)*m15 + (91560:ℝ)*m16 + (15561:ℝ)*m18 + (-66864:ℝ)*m19 + (-18984:ℝ)*m20 + (-372628:ℝ)*m21 + (-46142:ℝ)*m22 + (-12768:ℝ)*m23 + (-257384:ℝ)*m24 + (486068:ℝ)*m25 + (-23016:ℝ)*m26 + (-493833:ℝ)*m27 + (173983:ℝ)*m28 + (-243034:ℝ)*m29 + (-278250:ℝ)*m30 + (417404:ℝ)*m31 + (-420380:ℝ)*m32 + (-610110:ℝ)*m33 + (176820:ℝ)*m34 + (292350:ℝ)*m35 + (-263768:ℝ)*m36 + (52778:ℝ)*m37 + (-240565:ℝ)*m38 + (210190:ℝ)*m39 + (-133728:ℝ)*m40 + (-133728:ℝ)*m41 + (-17220:ℝ)*m45 + (-17220:ℝ)*m46 + (17220:ℝ)*m47 + (-4305:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (17220:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (6888:ℝ)*(((-13:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (354573:ℝ)*m0 + (-100806:ℝ)*m1 + (-100806:ℝ)*m2 + (-473094:ℝ)*m3 + (365400:ℝ)*m4 + (-365400:ℝ)*m5 + (154457:ℝ)*m6 + (190163:ℝ)*m7 + (15119:ℝ)*m8 + (-102123:ℝ)*m9 + (102123:ℝ)*m10 + (265078:ℝ)*m11 + (-28204:ℝ)*m12 + (-52836:ℝ)*m13 + (-88788:ℝ)*m14 + (210928:ℝ)*m15 + (126462:ℝ)*m16 + (9387:ℝ)*m18 + (-88788:ℝ)*m19 + (-24339:ℝ)*m20 + (-528928:ℝ)*m21 + (-72110:ℝ)*m22 + (-18564:ℝ)*m23 + (-355721:ℝ)*m24 + (660356:ℝ)*m25 + (-38766:ℝ)*m26 + (-674220:ℝ)*m27 + (238402:ℝ)*m28 + (-330178:ℝ)*m29 + (-417102:ℝ)*m30 + (577166:ℝ)*m31 + (-588368:ℝ)*m32 + (-806184:ℝ)*m33 + (238938:ℝ)*m34 + (417162:ℝ)*m35 + (-365003:ℝ)*m36 + (93110:ℝ)*m37 + (-335971:ℝ)*m38 + (294184:ℝ)*m39 + (-177576:ℝ)*m40 + (-177576:ℝ)*m41 + (-6888:ℝ)*m45 + (-6888:ℝ)*m46 + (-3444:ℝ)*m47 + (-10332:ℝ)*m48 + (-22386:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6888:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (6888:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (64899:ℝ)*m0 + (-16722:ℝ)*m1 + (-16722:ℝ)*m2 + (-89466:ℝ)*m3 + (65856:ℝ)*m4 + (-65856:ℝ)*m5 + (27421:ℝ)*m6 + (39397:ℝ)*m7 + (1525:ℝ)*m8 + (-19383:ℝ)*m9 + (19383:ℝ)*m10 + (48386:ℝ)*m11 + (-9794:ℝ)*m12 + (-4914:ℝ)*m13 + (-20580:ℝ)*m14 + (41276:ℝ)*m15 + (22470:ℝ)*m16 + (5061:ℝ)*m18 + (-20580:ℝ)*m19 + (-3087:ℝ)*m20 + (-90112:ℝ)*m21 + (-20786:ℝ)*m22 + (-5124:ℝ)*m23 + (-68917:ℝ)*m24 + (123484:ℝ)*m25 + (-1246:ℝ)*m26 + (-122774:ℝ)*m27 + (48128:ℝ)*m28 + (-61742:ℝ)*m29 + (-78106:ℝ)*m30 + (106150:ℝ)*m31 + (-103240:ℝ)*m32 + (-151404:ℝ)*m33 + (43386:ℝ)*m34 + (71334:ℝ)*m35 + (-71479:ℝ)*m36 + (15466:ℝ)*m37 + (-57329:ℝ)*m38 + (51620:ℝ)*m39 + (-34272:ℝ)*m40 + (-34272:ℝ)*m41 + (-6888:ℝ)*m46 + (3444:ℝ)*m47 + (-3444:ℝ)*m48 + (-3444:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6888:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram182
#print axioms Erdos132.NineIntegralGram182.spectrum
