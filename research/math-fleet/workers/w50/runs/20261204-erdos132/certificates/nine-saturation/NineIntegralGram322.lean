import NineGramPencil

namespace Erdos132.NineIntegralGram322
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 322. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x44d69d4986686e92e02ca8c3288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 1-v 5)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 3-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 0-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 3-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 4-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 0-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 3) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 4-v 0) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 4-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 3-v 3) (v 2+v 0-v 1) (v 2+v 0-v 3) (v 2+v 3-v 0)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 4-v 0) (v 2+v 0-v 1) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 3) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 2+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 2+v 1-v 1) (v 2+v 1-v 5) (v 2+v 0-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 3) (v 2+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 0) (v 2+v 1-v 1) (v 2+v 1-v 5) (v 2+v 4-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 0) (v 2+v 1-v 1) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 3-v 3) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m19
  unfold cofactor at m19
  have m20 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 3-v 3) (v 2+v 1-v 5) (v 2+v 0-v 3) (v 2+v 3-v 0)=0 at m20
  unfold cofactor at m20
  have m21 := minor real 1 2 3 4 7 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 1) (v 1+v 3-v 3) (v 1+v 4-v 0) (v 2+v 1-v 5) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m21
  unfold cofactor at m21
  have m22 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 2)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 4-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 1-v 8)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 0-v 2)=0 at m28
  simp only [cofactor,zero] at m28
  have m30 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 4-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 0-v 2)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 3-v 5) (v 1+v 3-v 3) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 3-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 3-v 3) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 3-v 5)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 4-v 0) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 4-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m39 := minor real 1 2 4 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 0-v 2)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 3) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 3-v 5)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 4-v 0) (v 1+v 1-v 1) (v 1+v 2-v 5) (v 1+v 4-v 3)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 0-v 2)=0 at m44
  simp only [cofactor,zero] at m44
  have m46 := minor real 1 2 4 5 7 8
  change cofactor (v 0+v 3-v 1) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 3-v 5) (v 1+v 3-v 3) (v 1+v 4-v 0) (v 1+v 3-v 2) (v 1+v 3-v 5) (v 1+v 4-v 3)=0 at m46
  unfold cofactor at m46
  have m49 := minor real 1 4 7 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 3+v 0-v 4) (v 3+v 1-v 5) (v 3+v 3-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c1 : ((-1:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (108:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-162:ℝ)*m0 + (10142:ℝ)*m1 + (1368:ℝ)*m3 + (-10796:ℝ)*m4 + (432:ℝ)*m5 + (-840:ℝ)*m6 + (-5184:ℝ)*m7 + (10556:ℝ)*m8 + (192:ℝ)*m10 + (-216:ℝ)*m11 + (-6802:ℝ)*m12 + (432:ℝ)*m13 + (-792:ℝ)*m14 + (-7714:ℝ)*m15 + (-7594:ℝ)*m16 + (-528:ℝ)*m17 + (432:ℝ)*m18 + (1056:ℝ)*m20 + (3737:ℝ)*m22 + (6706:ℝ)*m23 + (-10438:ℝ)*m24 + (-378:ℝ)*m25 + (-42:ℝ)*m26 + (-3660:ℝ)*m27 + (4498:ℝ)*m28 + (622:ℝ)*m30 + (486:ℝ)*m31 + (-1146:ℝ)*m32 + (1144:ℝ)*m33 + (-624:ℝ)*m34 + (282:ℝ)*m35 + (192:ℝ)*m36 + (792:ℝ)*m39 + (1566:ℝ)*m40 + (-2962:ℝ)*m41 + (-10028:ℝ)*m42 + (792:ℝ)*m43 + (-2094:ℝ)*m44 + (216:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (54:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-81:ℝ)*m0 + (-22664:ℝ)*m1 + (-2934:ℝ)*m3 + (24164:ℝ)*m4 + (-108:ℝ)*m5 + (2154:ℝ)*m6 + (11664:ℝ)*m7 + (-23618:ℝ)*m8 + (438:ℝ)*m10 + (54:ℝ)*m11 + (16078:ℝ)*m12 + (-108:ℝ)*m13 + (1656:ℝ)*m14 + (17278:ℝ)*m15 + (17734:ℝ)*m16 + (618:ℝ)*m17 + (-108:ℝ)*m18 + (-2208:ℝ)*m20 + (-8852:ℝ)*m22 + (-15568:ℝ)*m23 + (24682:ℝ)*m24 + (702:ℝ)*m25 + (-354:ℝ)*m26 + (7962:ℝ)*m27 + (-10318:ℝ)*m28 + (-2140:ℝ)*m30 + (-1458:ℝ)*m31 + (2352:ℝ)*m32 + (-2392:ℝ)*m33 + (2100:ℝ)*m34 + (-678:ℝ)*m35 + (-534:ℝ)*m36 + (-1656:ℝ)*m39 + (-3672:ℝ)*m40 + (5884:ℝ)*m41 + (23000:ℝ)*m42 + (-1656:ℝ)*m43 + (4776:ℝ)*m44 + (-54:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (54:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (108:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-162:ℝ)*m0 + (29252:ℝ)*m1 + (4068:ℝ)*m3 + (-32048:ℝ)*m4 + (108:ℝ)*m5 + (-2802:ℝ)*m6 + (-16686:ℝ)*m7 + (31178:ℝ)*m8 + (-762:ℝ)*m10 + (-54:ℝ)*m11 + (-21478:ℝ)*m12 + (108:ℝ)*m13 + (-2142:ℝ)*m14 + (-23326:ℝ)*m15 + (-23620:ℝ)*m16 + (-456:ℝ)*m17 + (108:ℝ)*m18 + (2856:ℝ)*m20 + (12929:ℝ)*m22 + (21130:ℝ)*m23 + (-34618:ℝ)*m24 + (-216:ℝ)*m25 + (1002:ℝ)*m26 + (-10716:ℝ)*m27 + (14422:ℝ)*m28 + (3328:ℝ)*m30 + (2430:ℝ)*m31 + (-2514:ℝ)*m32 + (3094:ℝ)*m33 + (-2748:ℝ)*m34 + (354:ℝ)*m35 + (696:ℝ)*m36 + (2142:ℝ)*m39 + (5130:ℝ)*m40 + (-7558:ℝ)*m41 + (-30722:ℝ)*m42 + (2142:ℝ)*m43 + (-6558:ℝ)*m44 + (54:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (54:ℝ)*(((-13:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (162:ℝ)*m0 + (150523:ℝ)*m1 + (15858:ℝ)*m3 + (-165979:ℝ)*m4 + (-351:ℝ)*m5 + (-14586:ℝ)*m6 + (-83835:ℝ)*m7 + (158965:ℝ)*m8 + (-486:ℝ)*m9 + (-4449:ℝ)*m10 + (54:ℝ)*m11 + (-106574:ℝ)*m12 + (-108:ℝ)*m13 + (-11385:ℝ)*m14 + (-120008:ℝ)*m15 + (-117959:ℝ)*m16 + (24:ℝ)*m17 + (-108:ℝ)*m18 + (-486:ℝ)*m19 + (14532:ℝ)*m20 + (486:ℝ)*m21 + (65002:ℝ)*m22 + (106004:ℝ)*m23 + (-173624:ℝ)*m24 + (-2457:ℝ)*m25 + (3426:ℝ)*m26 + (-57756:ℝ)*m27 + (74750:ℝ)*m28 + (14537:ℝ)*m30 + (10206:ℝ)*m31 + (-16494:ℝ)*m32 + (15905:ℝ)*m33 + (-15126:ℝ)*m34 + (4560:ℝ)*m35 + (3084:ℝ)*m36 + (11385:ℝ)*m39 + (25002:ℝ)*m40 + (-41492:ℝ)*m41 + (-158989:ℝ)*m42 + (10899:ℝ)*m43 + (-32268:ℝ)*m44 + (486:ℝ)*m46 + (-54:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (54:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (108:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-162:ℝ)*m0 + (31979:ℝ)*m1 + (162:ℝ)*m2 + (3582:ℝ)*m3 + (-35504:ℝ)*m4 + (108:ℝ)*m5 + (-3450:ℝ)*m6 + (-18306:ℝ)*m7 + (34148:ℝ)*m8 + (-1248:ℝ)*m10 + (-54:ℝ)*m11 + (-22963:ℝ)*m12 + (108:ℝ)*m13 + (-2385:ℝ)*m14 + (-26188:ℝ)*m15 + (-25348:ℝ)*m16 + (30:ℝ)*m17 + (108:ℝ)*m18 + (3504:ℝ)*m20 + (14360:ℝ)*m22 + (22777:ℝ)*m23 + (-37723:ℝ)*m24 + (-378:ℝ)*m25 + (840:ℝ)*m26 + (-12498:ℝ)*m27 + (16231:ℝ)*m28 + (3355:ℝ)*m30 + (2592:ℝ)*m31 + (-3486:ℝ)*m32 + (3445:ℝ)*m33 + (-3396:ℝ)*m34 + (840:ℝ)*m35 + (858:ℝ)*m36 + (2385:ℝ)*m39 + (5616:ℝ)*m40 + (-8800:ℝ)*m41 + (-34178:ℝ)*m42 + (2385:ℝ)*m43 + (-7206:ℝ)*m44 + (54:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram322
#print axioms Erdos132.NineIntegralGram322.spectrum
