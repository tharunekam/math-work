import NineGramPencil

namespace Erdos132.NineIntegralGram153
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 153. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4808926594ab4408435020cb408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-13:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 0-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 2-v 5)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 3-v 2)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 1-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 3-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 0+v 0-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 5)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 0-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 2-v 5) (v 0+v 3-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 2-v 5) (v 0+v 1-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 0+v 0-v 0) (v 0+v 2-v 5) (v 0+v 3-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 2-v 5) (v 0+v 0-v 3)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 0+v 1-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 0+v 3-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 0+v 0-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 3-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 0-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 0-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 3-v 1) (v 0+v 0-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 0+v 1-v 4) (v 0+v 0-v 8) (v 0+v 3-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 0+v 1-v 4) (v 0+v 0-v 8) (v 0+v 1-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 3-v 2) (v 0+v 1-v 4) (v 0+v 0-v 8) (v 0+v 3-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 0+v 1-v 4) (v 0+v 0-v 8) (v 0+v 0-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 3-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 1-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 3-v 1)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 0-v 3)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 0+v 1-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 0+v 3-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 0+v 0-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 0+v 1-v 4) (v 0+v 1-v 2) (v 0+v 3-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 0+v 1-v 4) (v 0+v 1-v 2) (v 0+v 0-v 3)=0 at m34
  simp only [cofactor,zero] at m34
  have m37 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 0-v 0) (v 0+v 2-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 2)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 0-v 0) (v 0+v 2-v 4) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 1)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 0-v 0) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 3)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 0-v 0) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 2)=0 at m40
  simp only [cofactor,zero] at m40
  have m42 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 3-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 1-v 2)=0 at m43
  simp only [cofactor,zero] at m43
  have m46 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 2+v 0-v 4) (v 2+v 0-v 5) (v 2+v 3-v 1)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 2+v 0-v 4) (v 2+v 0-v 5) (v 2+v 3-v 2)=0 at m47
  simp only [cofactor,zero] at m47
  have c1 : ((-4:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (84:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (-138:ℝ)*m0 + (-42:ℝ)*m1 + (-132:ℝ)*m2 + (186:ℝ)*m3 + (322:ℝ)*m4 + (26:ℝ)*m5 + (-201:ℝ)*m6 + (30:ℝ)*m7 + (29:ℝ)*m8 + (29:ℝ)*m9 + (-37:ℝ)*m10 + (-17:ℝ)*m11 + (-56:ℝ)*m12 + (-44:ℝ)*m13 + (-89:ℝ)*m14 + (-90:ℝ)*m15 + (21:ℝ)*m16 + (120:ℝ)*m17 + (-233:ℝ)*m18 + (-65:ℝ)*m19 + (-42:ℝ)*m20 + (-151:ℝ)*m22 + (42:ℝ)*m23 + (188:ℝ)*m24 + (19:ℝ)*m25 + (-5:ℝ)*m26 + (20:ℝ)*m27 + (25:ℝ)*m28 + (25:ℝ)*m29 + (21:ℝ)*m30 + (-20:ℝ)*m31 + (-9:ℝ)*m32 + (52:ℝ)*m33 + (-20:ℝ)*m34 + (134:ℝ)*m37 + (134:ℝ)*m38 + (134:ℝ)*m39 + (-42:ℝ)*m40 + (-42:ℝ)*m42 + (-84:ℝ)*m43 + (-84:ℝ)*m46 + (28:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (84:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (168:ℝ)*(((-7:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (-543:ℝ)*m0 + (-126:ℝ)*m1 + (-786:ℝ)*m2 + (685:ℝ)*m3 + (1435:ℝ)*m4 + (193:ℝ)*m5 + (-648:ℝ)*m6 + (213:ℝ)*m7 + (124:ℝ)*m8 + (61:ℝ)*m9 + (-101:ℝ)*m10 + (-78:ℝ)*m11 + (-210:ℝ)*m12 + (-66:ℝ)*m13 + (-228:ℝ)*m14 + (-387:ℝ)*m15 + (147:ℝ)*m16 + (495:ℝ)*m17 + (-1179:ℝ)*m18 + (-437:ℝ)*m19 + (-140:ℝ)*m20 + (-510:ℝ)*m22 + (224:ℝ)*m23 + (800:ℝ)*m24 + (74:ℝ)*m25 + (66:ℝ)*m26 + (114:ℝ)*m27 + (48:ℝ)*m28 + (48:ℝ)*m29 + (238:ℝ)*m30 + (40:ℝ)*m31 + (130:ℝ)*m32 + (316:ℝ)*m33 + (40:ℝ)*m34 + (432:ℝ)*m37 + (432:ℝ)*m38 + (432:ℝ)*m39 + (-168:ℝ)*m40 + (-168:ℝ)*m42 + (-336:ℝ)*m43 + (-252:ℝ)*m46 + (84:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (168:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (336:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (-423:ℝ)*m0 + (-84:ℝ)*m1 + (198:ℝ)*m2 + (351:ℝ)*m3 + (329:ℝ)*m4 + (3:ℝ)*m5 + (-570:ℝ)*m6 + (-339:ℝ)*m7 + (142:ℝ)*m8 + (247:ℝ)*m9 + (-291:ℝ)*m10 + (8:ℝ)*m11 + (-126:ℝ)*m12 + (-270:ℝ)*m13 + (-318:ℝ)*m14 + (-159:ℝ)*m15 + (-147:ℝ)*m16 + (51:ℝ)*m17 + (115:ℝ)*m18 + (213:ℝ)*m19 + (224:ℝ)*m20 + (-372:ℝ)*m22 + (84:ℝ)*m23 + (320:ℝ)*m24 + (164:ℝ)*m25 + (-136:ℝ)*m26 + (-44:ℝ)*m27 + (92:ℝ)*m28 + (92:ℝ)*m29 + (-224:ℝ)*m30 + (-96:ℝ)*m31 + (-256:ℝ)*m32 + (-232:ℝ)*m33 + (-96:ℝ)*m34 + (380:ℝ)*m37 + (380:ℝ)*m38 + (380:ℝ)*m39 + (168:ℝ)*m40 + (-168:ℝ)*m42 + (-168:ℝ)*m46 + (56:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (336:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (84:ℝ)*(((-9:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (-396:ℝ)*m0 + (-84:ℝ)*m1 + (-471:ℝ)*m2 + (517:ℝ)*m3 + (966:ℝ)*m4 + (158:ℝ)*m5 + (-501:ℝ)*m6 + (108:ℝ)*m7 + (68:ℝ)*m8 + (47:ℝ)*m9 + (-52:ℝ)*m10 + (-43:ℝ)*m11 + (-154:ℝ)*m12 + (-94:ℝ)*m13 + (-193:ℝ)*m14 + (-240:ℝ)*m15 + (63:ℝ)*m16 + (348:ℝ)*m17 + (-766:ℝ)*m18 + (-297:ℝ)*m19 + (-119:ℝ)*m20 + (-377:ℝ)*m22 + (140:ℝ)*m23 + (534:ℝ)*m24 + (67:ℝ)*m25 + (17:ℝ)*m26 + (58:ℝ)*m27 + (41:ℝ)*m28 + (41:ℝ)*m29 + (112:ℝ)*m30 + (-9:ℝ)*m31 + (46:ℝ)*m32 + (183:ℝ)*m33 + (-9:ℝ)*m34 + (334:ℝ)*m37 + (334:ℝ)*m38 + (334:ℝ)*m39 + (-126:ℝ)*m40 + (-126:ℝ)*m42 + (-252:ℝ)*m43 + (-168:ℝ)*m46 + (56:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (84:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-13:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (168:ℝ)*(((-13:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (-1083:ℝ)*m0 + (-252:ℝ)*m1 + (-1518:ℝ)*m2 + (1299:ℝ)*m3 + (2765:ℝ)*m4 + (355:ℝ)*m5 + (-1230:ℝ)*m6 + (597:ℝ)*m7 + (106:ℝ)*m8 + (43:ℝ)*m9 + (-191:ℝ)*m10 + (-136:ℝ)*m11 + (-322:ℝ)*m12 + (-58:ℝ)*m13 + (-418:ℝ)*m14 + (-699:ℝ)*m15 + (357:ℝ)*m16 + (1023:ℝ)*m17 + (-2305:ℝ)*m18 + (-835:ℝ)*m19 + (-252:ℝ)*m20 + (-956:ℝ)*m22 + (504:ℝ)*m23 + (1588:ℝ)*m24 + (152:ℝ)*m25 + (128:ℝ)*m26 + (244:ℝ)*m27 + (116:ℝ)*m28 + (116:ℝ)*m29 + (504:ℝ)*m30 + (92:ℝ)*m31 + (264:ℝ)*m32 + (668:ℝ)*m33 + (92:ℝ)*m34 + (820:ℝ)*m37 + (820:ℝ)*m38 + (820:ℝ)*m39 + (-336:ℝ)*m40 + (-336:ℝ)*m42 + (-672:ℝ)*m43 + (-504:ℝ)*m46 + (224:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (168:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram153
#print axioms Erdos132.NineIntegralGram153.spectrum
