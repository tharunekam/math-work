import NineGramPencil

namespace Erdos132.NineIntegralGram498
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 498. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x48a555469201568542868803688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (7:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (7:ℝ)*v 2) = 0 ∧
    ((-13:ℝ)*v 0 + (7:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (7:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 5) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 3-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 3-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 0-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 0-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 4-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 0-v 0) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 2-v 2) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 2) (v 1+v 0-v 0) (v 1+v 2-v 2) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 2-v 2) (v 1+v 0-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 2-v 2) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 3-v 0) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 3-v 0) (v 2+v 3-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 1+v 0-v 0) (v 1+v 3-v 0) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 2+v 0-v 5) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 3-v 0) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 2) (v 1+v 0-v 0) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 0-v 5) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 3-v 5) (v 1+v 0-v 2) (v 2+v 0-v 5) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 2+v 0-v 5) (v 2+v 0-v 1) (v 2+v 0-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 0-v 5) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 0-v 1) (v 2+v 4-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 0-v 2) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 0-v 1) (v 2+v 4-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 5) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 5) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 0-v 2) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 5) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 4-v 1) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 3-v 5) (v 2+v 1-v 2) (v 2+v 3-v 0) (v 2+v 3-v 0)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 5) (v 2+v 1-v 2) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 2+v 1-v 2) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 1) (v 2+v 1-v 2) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 4) (v 0+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 1-v 2) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m31 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 1+v 3-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 3-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 0-v 2) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 1+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 1) (v 0+v 4-v 5) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 1+v 4-v 1) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 4) (v 0+v 0-v 2) (v 1+v 2-v 2) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 2-v 2) (v 1+v 3-v 5) (v 1+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m36
  simp only [cofactor,zero] at m36
  have m38 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 2-v 5) (v 0+v 0-v 2) (v 0+v 0-v 0) (v 1+v 2-v 2) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 2+v 2-v 8) (v 2+v 0-v 1) (v 2+v 0-v 1)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 2-v 5) (v 0+v 0-v 2) (v 0+v 4-v 5) (v 1+v 2-v 2) (v 1+v 0-v 5) (v 1+v 4-v 1) (v 2+v 2-v 8) (v 2+v 0-v 1) (v 2+v 4-v 5)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 7 8
  change cofactor (v 0+v 2-v 5) (v 0+v 0-v 0) (v 0+v 4-v 5) (v 1+v 2-v 2) (v 1+v 0-v 2) (v 1+v 4-v 1) (v 2+v 2-v 8) (v 2+v 0-v 1) (v 2+v 4-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 1) (v 0+v 3-v 4) (v 0+v 0-v 2) (v 1+v 3-v 0) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 2+v 3-v 0) (v 2+v 3-v 0) (v 2+v 0-v 1)=0 at m41
  unfold cofactor at m41
  have m42 := minor real 1 2 3 5 6 7
  change cofactor (v 0+v 3-v 4) (v 0+v 0-v 2) (v 0+v 0-v 0) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 1+v 0-v 2) (v 2+v 3-v 0) (v 2+v 0-v 1) (v 2+v 0-v 1)=0 at m42
  unfold cofactor at m42
  have m44 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 1) (v 3+v 1-v 0) (v 3+v 3-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 1) (v 3+v 1-v 0) (v 3+v 3-v 1)=0 at m45
  simp only [cofactor,zero] at m45
  have m47 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 3-v 0) (v 1+v 3-v 5) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 3-v 1)=0 at m47
  simp only [cofactor,zero] at m47
  have m51 := minor real 1 2 4 2 4 5
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 3-v 5) (v 3+v 1-v 0) (v 3+v 3-v 8) (v 3+v 3-v 1)=0 at m51
  simp only [cofactor,zero] at m51
  have c1 : ((-3:ℝ)*v 0 + (7:ℝ)*v 1) = 0 := by
    have vanishes : (1386:ℝ)*(((-3:ℝ)*v 0 + (7:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-12085:ℝ)*m0 + (976:ℝ)*m1 + (-3505:ℝ)*m2 + (13510:ℝ)*m3 + (-9477:ℝ)*m4 + (-3585:ℝ)*m5 + (-18170:ℝ)*m6 + (20354:ℝ)*m7 + (-23546:ℝ)*m8 + (3906:ℝ)*m9 + (-2058:ℝ)*m10 + (-924:ℝ)*m11 + (1806:ℝ)*m12 + (-798:ℝ)*m13 + (2940:ℝ)*m14 + (1134:ℝ)*m15 + (42:ℝ)*m16 + (-1659:ℝ)*m18 + (-2646:ℝ)*m19 + (6951:ℝ)*m20 + (10766:ℝ)*m21 + (-5129:ℝ)*m22 + (18956:ℝ)*m23 + (7238:ℝ)*m24 + (10114:ℝ)*m26 + (-13841:ℝ)*m27 + (3397:ℝ)*m28 + (2005:ℝ)*m29 + (924:ℝ)*m31 + (-1155:ℝ)*m32 + (1449:ℝ)*m33 + (2247:ℝ)*m34 + (3738:ℝ)*m35 + (-4494:ℝ)*m36 + (5040:ℝ)*m38 + (546:ℝ)*m39 + (1218:ℝ)*m40 + (-924:ℝ)*m41 + (-5292:ℝ)*m42 + (1848:ℝ)*m44 + (-1848:ℝ)*m45 + (462:ℝ)*m47 + (-462:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1386:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (7:ℝ)*v 2) = 0 := by
    have vanishes : (924:ℝ)*(((-1:ℝ)*v 0 + (7:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-9775:ℝ)*m0 + (3517:ℝ)*m1 + (-3967:ℝ)*m2 + (10276:ℝ)*m3 + (-4857:ℝ)*m4 + (-4971:ℝ)*m5 + (-15398:ℝ)*m6 + (17582:ℝ)*m7 + (-20774:ℝ)*m8 + (3906:ℝ)*m9 + (-2058:ℝ)*m10 + (-924:ℝ)*m11 + (1806:ℝ)*m12 + (-798:ℝ)*m13 + (2940:ℝ)*m14 + (1134:ℝ)*m15 + (42:ℝ)*m16 + (-1659:ℝ)*m18 + (-2646:ℝ)*m19 + (6951:ℝ)*m20 + (9149:ℝ)*m21 + (-5591:ℝ)*m22 + (14105:ℝ)*m23 + (5621:ℝ)*m24 + (8728:ℝ)*m26 + (-11762:ℝ)*m27 + (1318:ℝ)*m28 + (1312:ℝ)*m29 + (924:ℝ)*m31 + (-1155:ℝ)*m32 + (1449:ℝ)*m33 + (2247:ℝ)*m34 + (3738:ℝ)*m35 + (-4494:ℝ)*m36 + (5040:ℝ)*m38 + (546:ℝ)*m39 + (1218:ℝ)*m40 + (-924:ℝ)*m41 + (-5292:ℝ)*m42 + (1848:ℝ)*m44 + (-1848:ℝ)*m45 + (462:ℝ)*m47 + (-462:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (924:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-13:ℝ)*v 0 + (7:ℝ)*v 3) = 0 := by
    have vanishes : (2772:ℝ)*(((-13:ℝ)*v 0 + (7:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (35051:ℝ)*m0 + (-50381:ℝ)*m1 + (33335:ℝ)*m2 + (-39746:ℝ)*m3 + (33471:ℝ)*m4 + (59811:ℝ)*m5 + (73312:ℝ)*m6 + (-103384:ℝ)*m7 + (129424:ℝ)*m8 + (-32886:ℝ)*m9 + (20874:ℝ)*m10 + (15708:ℝ)*m11 + (-21882:ℝ)*m12 + (6510:ℝ)*m13 + (-27048:ℝ)*m14 + (-5166:ℝ)*m15 + (-9534:ℝ)*m16 + (17619:ℝ)*m18 + (18522:ℝ)*m19 + (-54663:ℝ)*m20 + (-62041:ℝ)*m21 + (52711:ℝ)*m22 + (-58387:ℝ)*m23 + (-17941:ℝ)*m24 + (-19404:ℝ)*m25 + (-51944:ℝ)*m26 + (76768:ℝ)*m27 + (4348:ℝ)*m28 + (-2606:ℝ)*m29 + (-15708:ℝ)*m31 + (19635:ℝ)*m32 + (-8757:ℝ)*m33 + (-15267:ℝ)*m34 + (-33558:ℝ)*m35 + (30534:ℝ)*m36 + (-38052:ℝ)*m38 + (-7518:ℝ)*m39 + (-4830:ℝ)*m40 + (15708:ℝ)*m41 + (37044:ℝ)*m42 + (-12012:ℝ)*m44 + (12012:ℝ)*m45 + (-7854:ℝ)*m47 + (7854:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2772:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (7:ℝ)*v 4) = 0 := by
    have vanishes : (2772:ℝ)*(((-9:ℝ)*v 0 + (7:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-12401:ℝ)*m0 + (-20149:ℝ)*m1 + (12283:ℝ)*m2 + (12362:ℝ)*m3 + (-7155:ℝ)*m4 + (20217:ℝ)*m5 + (1076:ℝ)*m6 + (-3260:ℝ)*m7 + (6452:ℝ)*m8 + (-3906:ℝ)*m9 + (2058:ℝ)*m10 + (924:ℝ)*m11 + (-1806:ℝ)*m12 + (798:ℝ)*m13 + (-2940:ℝ)*m14 + (-1134:ℝ)*m15 + (-42:ℝ)*m16 + (1659:ℝ)*m18 + (2646:ℝ)*m19 + (-6951:ℝ)*m20 + (-2681:ℝ)*m21 + (7439:ℝ)*m22 + (18235:ℝ)*m23 + (10549:ℝ)*m24 + (3284:ℝ)*m26 + (212:ℝ)*m27 + (3764:ℝ)*m28 + (-1774:ℝ)*m29 + (-924:ℝ)*m31 + (1155:ℝ)*m32 + (-1449:ℝ)*m33 + (-2247:ℝ)*m34 + (-3738:ℝ)*m35 + (4494:ℝ)*m36 + (-5040:ℝ)*m38 + (-546:ℝ)*m39 + (-1218:ℝ)*m40 + (924:ℝ)*m41 + (5292:ℝ)*m42 + (-1848:ℝ)*m44 + (1848:ℝ)*m45 + (-462:ℝ)*m47 + (462:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2772:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
    have vanishes : (1386:ℝ)*(((-4:ℝ)*v 0 + (7:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (-3854:ℝ)*m0 + (-9292:ℝ)*m1 + (2812:ℝ)*m2 + (10745:ℝ)*m3 + (-7848:ℝ)*m4 + (6357:ℝ)*m5 + (-1927:ℝ)*m6 + (-257:ℝ)*m7 + (3449:ℝ)*m8 + (-3906:ℝ)*m9 + (2058:ℝ)*m10 + (924:ℝ)*m11 + (-1806:ℝ)*m12 + (798:ℝ)*m13 + (-2940:ℝ)*m14 + (-1134:ℝ)*m15 + (-42:ℝ)*m16 + (1659:ℝ)*m18 + (2646:ℝ)*m19 + (-6951:ℝ)*m20 + (-1064:ℝ)*m21 + (4436:ℝ)*m22 + (10150:ℝ)*m23 + (7315:ℝ)*m24 + (2360:ℝ)*m26 + (-19:ℝ)*m27 + (761:ℝ)*m28 + (-619:ℝ)*m29 + (-924:ℝ)*m31 + (1155:ℝ)*m32 + (-1449:ℝ)*m33 + (-2247:ℝ)*m34 + (-3738:ℝ)*m35 + (4494:ℝ)*m36 + (-5040:ℝ)*m38 + (-546:ℝ)*m39 + (-1218:ℝ)*m40 + (924:ℝ)*m41 + (5292:ℝ)*m42 + (-1848:ℝ)*m44 + (1848:ℝ)*m45 + (-462:ℝ)*m47 + (462:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1386:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram498
#print axioms Erdos132.NineIntegralGram498.spectrum
