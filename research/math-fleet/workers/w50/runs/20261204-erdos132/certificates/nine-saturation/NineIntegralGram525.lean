import NineGramPencil

namespace Erdos132.NineIntegralGram525
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 525. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da212d98c985d70b32b2e3688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 3-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 4-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 1-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 1-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 3-v 3) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 3-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 4-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 3-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 2+v 0-v 5) (v 2+v 3-v 3) (v 2+v 4-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 3-v 3) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 3-v 3) (v 2+v 3-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 3-v 3) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 3-v 3) (v 2+v 1-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 4-v 1) (v 1+v 3-v 4) (v 2+v 0-v 5) (v 2+v 4-v 4) (v 2+v 3-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 4-v 1) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 4-v 4) (v 2+v 1-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 5) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 5) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 1-v 3)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 3-v 3) (v 2+v 1-v 3) (v 2+v 3-v 1) (v 2+v 3-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 4-v 1) (v 2+v 1-v 3) (v 2+v 3-v 1) (v 2+v 4-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 3-v 4) (v 2+v 1-v 3) (v 2+v 3-v 1) (v 2+v 3-v 1)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 2+v 1-v 3) (v 2+v 3-v 1) (v 2+v 1-v 3)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 2+v 1-v 3) (v 2+v 3-v 3) (v 2+v 4-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 3-v 4) (v 2+v 1-v 3) (v 2+v 3-v 3) (v 2+v 3-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 1-v 1) (v 2+v 1-v 3) (v 2+v 3-v 3) (v 2+v 1-v 3)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 4-v 1) (v 1+v 3-v 4) (v 2+v 1-v 3) (v 2+v 4-v 4) (v 2+v 3-v 1)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 3) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 4-v 1) (v 1+v 1-v 1) (v 2+v 1-v 3) (v 2+v 4-v 4) (v 2+v 1-v 3)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 4-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 4-v 4)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 4) (v 3+v 1-v 5) (v 3+v 3-v 8)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 3+v 0-v 4) (v 3+v 1-v 5) (v 3+v 3-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 1) (v 3+v 0-v 4) (v 3+v 1-v 5) (v 3+v 4-v 1)=0 at m37
  simp only [cofactor,zero] at m37
  have m39 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 3+v 0-v 4) (v 3+v 3-v 3) (v 3+v 4-v 1)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 3+v 0-v 1) (v 3+v 1-v 3) (v 3+v 3-v 8)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 1) (v 3+v 0-v 1) (v 3+v 1-v 3) (v 3+v 4-v 0)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 1) (v 3+v 1-v 3) (v 3+v 3-v 5)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 5 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 4-v 1) (v 3+v 0-v 1) (v 3+v 2-v 3) (v 3+v 4-v 0)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 5 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 3-v 5) (v 1+v 4-v 1) (v 3+v 0-v 1) (v 3+v 3-v 3) (v 3+v 4-v 0)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 5 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 1+v 0-v 3) (v 1+v 3-v 3) (v 1+v 4-v 1) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 4-v 0)=0 at m45
  simp only [cofactor,zero] at m45
  have c1 : ((-1:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (3360:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-3780:ℝ)*m0 + (-7732:ℝ)*m1 + (-32744:ℝ)*m2 + (-1888:ℝ)*m3 + (15940:ℝ)*m4 + (33984:ℝ)*m5 + (-6612:ℝ)*m7 + (4612:ℝ)*m8 + (-5888:ℝ)*m9 + (328:ℝ)*m10 + (-8540:ℝ)*m11 + (-3052:ℝ)*m12 + (9852:ℝ)*m13 + (-13552:ℝ)*m14 + (588:ℝ)*m15 + (-18800:ℝ)*m16 + (-26156:ℝ)*m17 + (660:ℝ)*m18 + (-12244:ℝ)*m19 + (-2520:ℝ)*m20 + (10644:ℝ)*m21 + (1940:ℝ)*m22 + (-1924:ℝ)*m23 + (-8140:ℝ)*m24 + (48624:ℝ)*m25 + (-15898:ℝ)*m26 + (-34765:ℝ)*m27 + (-18418:ℝ)*m28 + (6362:ℝ)*m29 + (50399:ℝ)*m30 + (26294:ℝ)*m31 + (-17641:ℝ)*m32 + (6266:ℝ)*m33 + (2520:ℝ)*m34 + (3780:ℝ)*m35 + (-2520:ℝ)*m36 + (7560:ℝ)*m37 + (-7560:ℝ)*m39 + (6720:ℝ)*m40 + (-16800:ℝ)*m41 + (5040:ℝ)*m42 + (5040:ℝ)*m44 + (8400:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (3360:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (420:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (630:ℝ)*m0 + (598:ℝ)*m1 + (9368:ℝ)*m2 + (100:ℝ)*m3 + (-4108:ℝ)*m4 + (-5958:ℝ)*m5 + (-606:ℝ)*m7 + (1028:ℝ)*m8 + (2708:ℝ)*m9 + (-1870:ℝ)*m10 + (5684:ℝ)*m11 + (-644:ℝ)*m12 + (-4218:ℝ)*m13 + (1036:ℝ)*m14 + (4200:ℝ)*m15 + (6890:ℝ)*m16 + (5372:ℝ)*m17 + (366:ℝ)*m18 + (3940:ℝ)*m19 + (1110:ℝ)*m21 + (-524:ℝ)*m22 + (-2582:ℝ)*m23 + (1996:ℝ)*m24 + (-11940:ℝ)*m25 + (2050:ℝ)*m26 + (9181:ℝ)*m27 + (4570:ℝ)*m28 + (-4082:ℝ)*m29 + (-12965:ℝ)*m30 + (-3260:ℝ)*m31 + (2407:ℝ)*m32 + (-4724:ℝ)*m33 + (-630:ℝ)*m35 + (1260:ℝ)*m36 + (-1260:ℝ)*m37 + (1260:ℝ)*m39 + (-420:ℝ)*m40 + (1680:ℝ)*m41 + (-1260:ℝ)*m43 + (-1260:ℝ)*m44 + (-840:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (420:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (1680:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (3780:ℝ)*m0 + (12862:ℝ)*m1 + (39818:ℝ)*m2 + (14254:ℝ)*m3 + (-32626:ℝ)*m4 + (-41868:ℝ)*m5 + (11364:ℝ)*m7 + (-4180:ℝ)*m8 + (-1240:ℝ)*m9 + (1616:ℝ)*m10 + (7028:ℝ)*m11 + (11368:ℝ)*m12 + (-12282:ℝ)*m13 + (14308:ℝ)*m14 + (6216:ℝ)*m15 + (22850:ℝ)*m16 + (22592:ℝ)*m17 + (12462:ℝ)*m18 + (36112:ℝ)*m19 + (2520:ℝ)*m20 + (-27492:ℝ)*m21 + (-14468:ℝ)*m22 + (21148:ℝ)*m23 + (18292:ℝ)*m24 + (-52512:ℝ)*m25 + (454:ℝ)*m26 + (42487:ℝ)*m27 + (25654:ℝ)*m28 + (-9710:ℝ)*m29 + (-70757:ℝ)*m30 + (-26402:ℝ)*m31 + (307:ℝ)*m32 + (-46766:ℝ)*m33 + (-2520:ℝ)*m34 + (-3780:ℝ)*m35 + (2520:ℝ)*m36 + (-7560:ℝ)*m37 + (7560:ℝ)*m39 + (840:ℝ)*m40 + (9240:ℝ)*m41 + (-5040:ℝ)*m42 + (-5040:ℝ)*m44 + (-15960:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1680:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-4:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (3360:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-11340:ℝ)*m0 + (141980:ℝ)*m1 + (-429488:ℝ)*m2 + (103688:ℝ)*m3 + (83092:ℝ)*m4 + (123408:ℝ)*m5 + (45156:ℝ)*m7 + (-91604:ℝ)*m8 + (-99584:ℝ)*m9 + (123352:ℝ)*m10 + (-216356:ℝ)*m11 + (117068:ℝ)*m12 + (109500:ℝ)*m13 + (109088:ℝ)*m14 + (-39228:ℝ)*m15 + (-190760:ℝ)*m16 + (-382292:ℝ)*m17 + (46596:ℝ)*m18 + (54164:ℝ)*m19 + (-17640:ℝ)*m20 + (-101604:ℝ)*m21 + (52796:ℝ)*m22 + (144692:ℝ)*m23 + (-78244:ℝ)*m24 + (494736:ℝ)*m25 + (-226942:ℝ)*m26 + (-338239:ℝ)*m27 + (-305062:ℝ)*m28 + (151646:ℝ)*m29 + (566501:ℝ)*m30 + (263666:ℝ)*m31 + (-97267:ℝ)*m32 + (49310:ℝ)*m33 + (17640:ℝ)*m34 + (11340:ℝ)*m35 + (-47880:ℝ)*m36 + (22680:ℝ)*m37 + (-22680:ℝ)*m39 + (-3360:ℝ)*m40 + (-6720:ℝ)*m41 + (5040:ℝ)*m42 + (5040:ℝ)*m44 + (-11760:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (3360:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (3360:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-1260:ℝ)*m0 + (15992:ℝ)*m1 + (-47252:ℝ)*m2 + (21404:ℝ)*m3 + (6544:ℝ)*m4 + (5832:ℝ)*m5 + (12324:ℝ)*m7 + (-13460:ℝ)*m8 + (-16400:ℝ)*m9 + (15016:ℝ)*m10 + (-30212:ℝ)*m11 + (17108:ℝ)*m12 + (12408:ℝ)*m13 + (14168:ℝ)*m14 + (-13524:ℝ)*m15 + (-22220:ℝ)*m16 + (-30908:ℝ)*m17 + (8832:ℝ)*m18 + (13532:ℝ)*m19 + (2520:ℝ)*m20 + (-28452:ℝ)*m21 + (-5188:ℝ)*m22 + (31268:ℝ)*m23 + (-148:ℝ)*m24 + (49488:ℝ)*m25 + (-24646:ℝ)*m26 + (-33163:ℝ)*m27 + (-27166:ℝ)*m28 + (27350:ℝ)*m29 + (51353:ℝ)*m30 + (10778:ℝ)*m31 + (-13663:ℝ)*m32 + (-10186:ℝ)*m33 + (-2520:ℝ)*m34 + (1260:ℝ)*m35 + (-7560:ℝ)*m36 + (2520:ℝ)*m37 + (-2520:ℝ)*m39 + (1680:ℝ)*m40 + (-1680:ℝ)*m41 + (-5040:ℝ)*m42 + (5040:ℝ)*m44 + (-6720:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (3360:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram525
#print axioms Erdos132.NineIntegralGram525.spectrum
