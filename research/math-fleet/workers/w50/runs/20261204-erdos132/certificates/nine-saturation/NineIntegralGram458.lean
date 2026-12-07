import NineGramPencil

namespace Erdos132.NineIntegralGram458
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 458. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x11941a0008c804ab1b44c68a688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 2-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 2-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 3) (v 2+v 1-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 2-v 3) (v 2+v 2-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 2-v 3) (v 2+v 3-v 0)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 2-v 0) (v 2+v 3-v 0)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m23
  simp only [cofactor,zero] at m23
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 2-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 2-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 1-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 2-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 2-v 3) (v 2+v 3-v 0)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 2-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 2+v 1-v 5) (v 2+v 2-v 0) (v 2+v 3-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 2-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 2-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 2-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 2-v 3) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 2-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 1) (v 0+v 2-v 2) (v 0+v 1-v 3) (v 1+v 2-v 5) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 2-v 3) (v 2+v 1-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m42 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 3-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 2-v 0)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 1-v 0)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 2-v 2)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 1) (v 3+v 1-v 2) (v 3+v 3-v 3)=0 at m46
  simp only [cofactor,zero] at m46
  have m49 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 2-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c1 : ((-7:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (96:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-68:ℝ)*m0 + (-1723:ℝ)*m1 + (-1708:ℝ)*m2 + (1663:ℝ)*m3 + (924:ℝ)*m4 + (388:ℝ)*m5 + (-1025:ℝ)*m6 + (-708:ℝ)*m7 + (-35:ℝ)*m8 + (-2002:ℝ)*m9 + (3178:ℝ)*m10 + (1068:ℝ)*m11 + (-64:ℝ)*m12 + (647:ℝ)*m13 + (-3273:ℝ)*m14 + (876:ℝ)*m15 + (-1224:ℝ)*m16 + (1080:ℝ)*m17 + (-45:ℝ)*m18 + (1663:ℝ)*m19 + (-2588:ℝ)*m20 + (-388:ℝ)*m21 + (912:ℝ)*m22 + (-388:ℝ)*m23 + (-1732:ℝ)*m26 + (-1274:ℝ)*m27 + (5832:ℝ)*m28 + (-1602:ℝ)*m29 + (-3316:ℝ)*m30 + (5048:ℝ)*m31 + (-3272:ℝ)*m32 + (-1746:ℝ)*m33 + (-1860:ℝ)*m34 + (6542:ℝ)*m35 + (-1476:ℝ)*m36 + (2594:ℝ)*m37 + (-4086:ℝ)*m38 + (6214:ℝ)*m39 + (108:ℝ)*m40 + (-864:ℝ)*m42 + (-240:ℝ)*m43 + (768:ℝ)*m44 + (-1168:ℝ)*m45 + (2368:ℝ)*m46 + (336:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (192:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-340:ℝ)*m0 + (1111:ℝ)*m1 + (724:ℝ)*m2 + (-643:ℝ)*m3 + (-516:ℝ)*m4 + (-388:ℝ)*m5 + (941:ℝ)*m6 + (108:ℝ)*m7 + (143:ℝ)*m8 + (106:ℝ)*m9 + (-1690:ℝ)*m10 + (-372:ℝ)*m11 + (-32:ℝ)*m12 + (445:ℝ)*m13 + (1845:ℝ)*m14 + (-420:ℝ)*m15 + (576:ℝ)*m16 + (-384:ℝ)*m17 + (33:ℝ)*m18 + (-643:ℝ)*m19 + (1124:ℝ)*m20 + (388:ℝ)*m21 + (-96:ℝ)*m22 + (388:ℝ)*m23 + (724:ℝ)*m26 + (410:ℝ)*m27 + (-2304:ℝ)*m28 + (618:ℝ)*m29 + (1204:ℝ)*m30 + (-1688:ℝ)*m31 + (1496:ℝ)*m32 + (954:ℝ)*m33 + (828:ℝ)*m34 + (-2462:ℝ)*m35 + (516:ℝ)*m36 + (-914:ℝ)*m37 + (1206:ℝ)*m38 + (-2662:ℝ)*m39 + (36:ℝ)*m40 + (288:ℝ)*m42 + (192:ℝ)*m43 + (-288:ℝ)*m44 + (688:ℝ)*m45 + (-592:ℝ)*m46 + (-192:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (24:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (34:ℝ)*m0 + (-127:ℝ)*m1 + (-115:ℝ)*m2 + (43:ℝ)*m3 + (144:ℝ)*m4 + (52:ℝ)*m5 + (-221:ℝ)*m6 + (-21:ℝ)*m7 + (43:ℝ)*m8 + (-250:ℝ)*m9 + (514:ℝ)*m10 + (-9:ℝ)*m11 + (-40:ℝ)*m12 + (158:ℝ)*m13 + (-399:ℝ)*m14 + (9:ℝ)*m15 + (36:ℝ)*m16 + (12:ℝ)*m17 + (-12:ℝ)*m18 + (43:ℝ)*m19 + (-68:ℝ)*m20 + (-52:ℝ)*m21 + (36:ℝ)*m22 + (-52:ℝ)*m23 + (-145:ℝ)*m26 + (-98:ℝ)*m27 + (369:ℝ)*m28 + (-3:ℝ)*m29 + (-259:ℝ)*m30 + (356:ℝ)*m31 + (-344:ℝ)*m32 + (-300:ℝ)*m34 + (572:ℝ)*m35 + (-123:ℝ)*m36 + (218:ℝ)*m37 + (-351:ℝ)*m38 + (565:ℝ)*m39 + (-9:ℝ)*m40 + (-72:ℝ)*m42 + (60:ℝ)*m44 + (-70:ℝ)*m45 + (226:ℝ)*m46 + (12:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (192:ℝ)*(((-13:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (116:ℝ)*m0 + (-6599:ℝ)*m1 + (-5996:ℝ)*m2 + (5267:ℝ)*m3 + (4308:ℝ)*m4 + (1796:ℝ)*m5 + (-4957:ℝ)*m6 + (-2484:ℝ)*m7 + (113:ℝ)*m8 + (-7514:ℝ)*m9 + (13850:ℝ)*m10 + (3084:ℝ)*m11 + (-416:ℝ)*m12 + (2923:ℝ)*m13 + (-13365:ℝ)*m14 + (2316:ℝ)*m15 + (-3312:ℝ)*m16 + (3216:ℝ)*m17 + (-489:ℝ)*m18 + (5267:ℝ)*m19 + (-8212:ℝ)*m20 + (-1796:ℝ)*m21 + (3360:ℝ)*m22 + (-1796:ℝ)*m23 + (-6284:ℝ)*m26 + (-4858:ℝ)*m27 + (21384:ℝ)*m28 + (-5394:ℝ)*m29 + (-12284:ℝ)*m30 + (18520:ℝ)*m31 + (-12376:ℝ)*m32 + (-5850:ℝ)*m33 + (-8172:ℝ)*m34 + (24910:ℝ)*m35 + (-5676:ℝ)*m36 + (9970:ℝ)*m37 + (-15534:ℝ)*m38 + (24110:ℝ)*m39 + (324:ℝ)*m40 + (-3168:ℝ)*m42 + (-672:ℝ)*m43 + (2880:ℝ)*m44 + (-4160:ℝ)*m45 + (8864:ℝ)*m46 + (960:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (24:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-2:ℝ)*m0 + (-183:ℝ)*m1 + (-167:ℝ)*m2 + (161:ℝ)*m3 + (116:ℝ)*m4 + (54:ℝ)*m5 + (-155:ℝ)*m6 + (-85:ℝ)*m7 + (3:ℝ)*m8 + (-226:ℝ)*m9 + (416:ℝ)*m10 + (95:ℝ)*m11 + (-16:ℝ)*m12 + (92:ℝ)*m13 + (-397:ℝ)*m14 + (73:ℝ)*m15 + (-102:ℝ)*m16 + (98:ℝ)*m17 + (-14:ℝ)*m18 + (161:ℝ)*m19 + (-250:ℝ)*m20 + (-54:ℝ)*m21 + (112:ℝ)*m22 + (-54:ℝ)*m23 + (-195:ℝ)*m26 + (-144:ℝ)*m27 + (639:ℝ)*m28 + (-155:ℝ)*m29 + (-373:ℝ)*m30 + (560:ℝ)*m31 + (-368:ℝ)*m32 + (-174:ℝ)*m33 + (-244:ℝ)*m34 + (746:ℝ)*m35 + (-169:ℝ)*m36 + (304:ℝ)*m37 + (-471:ℝ)*m38 + (721:ℝ)*m39 + (9:ℝ)*m40 + (-96:ℝ)*m42 + (-20:ℝ)*m43 + (92:ℝ)*m44 + (-122:ℝ)*m45 + (266:ℝ)*m46 + (24:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram458
#print axioms Erdos132.NineIntegralGram458.spectrum
