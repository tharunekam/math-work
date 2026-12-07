import NineGramPencil

namespace Erdos132.NineIntegralGram327
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 327. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x1b10108842940b6ab908653288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (7:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (7:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (7:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (7:ℝ)*v 4) = 0 ∧
    ((-9:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 1-v 5)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 1-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 1-v 3) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 1-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 3) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 1-v 3) (v 1+v 1-v 2) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 1-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 3-v 1) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 3-v 1) (v 1+v 1-v 2) (v 2+v 0-v 1) (v 2+v 3-v 0) (v 2+v 1-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 3-v 1) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 3-v 0) (v 2+v 3-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 1-v 2) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 1-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 3-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 2) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 0) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 2+v 1-v 3) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 0) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 2-v 0) (v 2+v 1-v 3) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 0) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 1-v 2) (v 2+v 1-v 3) (v 2+v 1-v 5) (v 2+v 1-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 0) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 2+v 1-v 3) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 4) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 2-v 0) (v 2+v 1-v 3) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 1-v 2) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 1-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m33 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 1) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 2-v 3) (v 1+v 1-v 3) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m33
  simp only [cofactor,zero] at m33
  have m35 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 1) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 2-v 3) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 2+v 2-v 8) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 4) (v 0+v 2-v 3) (v 1+v 2-v 3) (v 1+v 3-v 1) (v 1+v 2-v 0) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 4) (v 0+v 1-v 5) (v 1+v 2-v 3) (v 1+v 3-v 1) (v 1+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 1-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m42 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 3) (v 1+v 1-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 4) (v 1+v 1-v 3) (v 1+v 2-v 0)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 0-v 4) (v 1+v 1-v 3) (v 1+v 1-v 1)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 3) (v 1+v 3-v 0)=0 at m45
  simp only [cofactor,zero] at m45
  have m47 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m47
  simp only [cofactor,zero] at m47
  have m49 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 3) (v 1+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m49
  simp only [cofactor,zero] at m49
  have c1 : ((-1:ℝ)*v 0 + (7:ℝ)*v 1) = 0 := by
    have vanishes : (84:ℝ)*(((-1:ℝ)*v 0 + (7:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (8246:ℝ)*m0 + (-8369:ℝ)*m1 + (1484:ℝ)*m2 + (1014:ℝ)*m3 + (2542:ℝ)*m4 + (398:ℝ)*m5 + (4275:ℝ)*m6 + (6022:ℝ)*m7 + (5460:ℝ)*m8 + (-508:ℝ)*m9 + (4290:ℝ)*m10 + (-3316:ℝ)*m11 + (-1316:ℝ)*m12 + (-5024:ℝ)*m13 + (-2562:ℝ)*m14 + (1316:ℝ)*m15 + (-342:ℝ)*m16 + (-470:ℝ)*m17 + (1925:ℝ)*m18 + (-413:ℝ)*m19 + (1091:ℝ)*m20 + (-2722:ℝ)*m21 + (-1406:ℝ)*m22 + (-4238:ℝ)*m23 + (932:ℝ)*m24 + (-2786:ℝ)*m25 + (1658:ℝ)*m26 + (875:ℝ)*m27 + (2512:ℝ)*m28 + (1687:ℝ)*m29 + (-5246:ℝ)*m30 + (-6584:ℝ)*m31 + (707:ℝ)*m33 + (749:ℝ)*m35 + (-2730:ℝ)*m36 + (-3486:ℝ)*m37 + (126:ℝ)*m42 + (-168:ℝ)*m45 + (-126:ℝ)*m47 + (252:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (84:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (7:ℝ)*v 2) = 0 := by
    have vanishes : (504:ℝ)*(((-4:ℝ)*v 0 + (7:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (-53417:ℝ)*m0 + (50983:ℝ)*m1 + (-13041:ℝ)*m2 + (-4518:ℝ)*m3 + (-18869:ℝ)*m4 + (4169:ℝ)*m5 + (-27236:ℝ)*m6 + (-50604:ℝ)*m7 + (-38500:ℝ)*m8 + (4839:ℝ)*m9 + (-17622:ℝ)*m10 + (40354:ℝ)*m11 + (9086:ℝ)*m12 + (32682:ℝ)*m13 + (-1071:ℝ)*m14 + (-9086:ℝ)*m15 + (7612:ℝ)*m16 + (-8137:ℝ)*m17 + (-14707:ℝ)*m18 + (6013:ℝ)*m19 + (123:ℝ)*m20 + (18063:ℝ)*m21 + (14906:ℝ)*m22 + (29188:ℝ)*m23 + (-5716:ℝ)*m24 + (11732:ℝ)*m25 + (-20765:ℝ)*m26 + (-3941:ℝ)*m27 + (-16341:ℝ)*m28 + (1876:ℝ)*m29 + (36062:ℝ)*m30 + (46538:ℝ)*m31 + (-3465:ℝ)*m33 + (-6181:ℝ)*m35 + (18564:ℝ)*m36 + (24773:ℝ)*m37 + (-504:ℝ)*m42 + (588:ℝ)*m43 + (-588:ℝ)*m44 + (672:ℝ)*m45 + (504:ℝ)*m47 + (-1008:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (504:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (7:ℝ)*v 3) = 0 := by
    have vanishes : (504:ℝ)*(((-3:ℝ)*v 0 + (7:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (66206:ℝ)*m0 + (-66544:ℝ)*m1 + (12159:ℝ)*m2 + (7647:ℝ)*m3 + (22649:ℝ)*m4 + (2047:ℝ)*m5 + (34817:ℝ)*m6 + (55959:ℝ)*m7 + (44821:ℝ)*m8 + (-4671:ℝ)*m9 + (27807:ℝ)*m10 + (-36322:ℝ)*m11 + (-10850:ℝ)*m12 + (-40998:ℝ)*m13 + (-12012:ℝ)*m14 + (10850:ℝ)*m15 + (-6478:ℝ)*m16 + (1564:ℝ)*m17 + (16471:ℝ)*m18 + (-5425:ℝ)*m19 + (4476:ℝ)*m20 + (-22662:ℝ)*m21 + (-15389:ℝ)*m22 + (-34354:ℝ)*m23 + (7438:ℝ)*m24 + (-17906:ℝ)*m25 + (18749:ℝ)*m26 + (5999:ℝ)*m27 + (20499:ℝ)*m28 + (7385:ℝ)*m29 + (-43727:ℝ)*m30 + (-54602:ℝ)*m31 + (5229:ℝ)*m33 + (6328:ℝ)*m35 + (-22533:ℝ)*m36 + (-29036:ℝ)*m37 + (504:ℝ)*m42 + (-588:ℝ)*m43 + (588:ℝ)*m44 + (-672:ℝ)*m45 + (-504:ℝ)*m47 + (1008:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (504:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (7:ℝ)*v 4) = 0 := by
    have vanishes : (504:ℝ)*(((-13:ℝ)*v 0 + (7:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (-151739:ℝ)*m0 + (154423:ℝ)*m1 + (-22281:ℝ)*m2 + (-23556:ℝ)*m3 + (-53297:ℝ)*m4 + (-4327:ℝ)*m5 + (-81272:ℝ)*m6 + (-133782:ℝ)*m7 + (-97342:ℝ)*m8 + (7983:ℝ)*m9 + (-60264:ℝ)*m10 + (88258:ℝ)*m11 + (25046:ℝ)*m12 + (94194:ℝ)*m13 + (19635:ℝ)*m14 + (-25046:ℝ)*m15 + (21484:ℝ)*m16 + (-5587:ℝ)*m17 + (-36001:ℝ)*m18 + (13111:ℝ)*m19 + (-7701:ℝ)*m20 + (53649:ℝ)*m21 + (38648:ℝ)*m22 + (74932:ℝ)*m23 + (-18304:ℝ)*m24 + (39452:ℝ)*m25 + (-44717:ℝ)*m26 + (-11963:ℝ)*m27 + (-47097:ℝ)*m28 + (-16100:ℝ)*m29 + (98228:ℝ)*m30 + (122594:ℝ)*m31 + (-14091:ℝ)*m33 + (-12481:ℝ)*m35 + (52542:ℝ)*m36 + (63791:ℝ)*m37 + (-756:ℝ)*m42 + (588:ℝ)*m43 + (-588:ℝ)*m44 + (2184:ℝ)*m45 + (756:ℝ)*m47 + (-1512:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (504:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-9:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
    have vanishes : (504:ℝ)*(((-9:ℝ)*v 0 + (7:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (13055:ℝ)*m0 + (-8581:ℝ)*m1 + (9576:ℝ)*m2 + (-3519:ℝ)*m3 + (3806:ℝ)*m4 + (-7922:ℝ)*m5 + (4295:ℝ)*m6 + (12351:ℝ)*m7 + (13237:ℝ)*m8 + (-2694:ℝ)*m9 + (1101:ℝ)*m10 + (-18316:ℝ)*m11 + (-2072:ℝ)*m12 + (-5688:ℝ)*m13 + (11151:ℝ)*m14 + (2072:ℝ)*m15 + (-814:ℝ)*m16 + (8857:ℝ)*m17 + (5068:ℝ)*m18 + (-2212:ℝ)*m19 + (-2889:ℝ)*m20 + (-3453:ℝ)*m21 + (-2459:ℝ)*m22 + (-10942:ℝ)*m23 + (754:ℝ)*m24 + (-1778:ℝ)*m25 + (7982:ℝ)*m26 + (2366:ℝ)*m27 + (2844:ℝ)*m28 + (-7441:ℝ)*m29 + (-9269:ℝ)*m30 + (-13376:ℝ)*m31 + (-924:ℝ)*m33 + (2863:ℝ)*m35 + (-4389:ℝ)*m36 + (-7385:ℝ)*m37 + (-252:ℝ)*m42 + (1176:ℝ)*m43 + (-1176:ℝ)*m44 + (336:ℝ)*m45 + (252:ℝ)*m47 + (-504:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (504:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram327
#print axioms Erdos132.NineIntegralGram327.spectrum
