import NineGramPencil

namespace Erdos132.NineIntegralGram177
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 177. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x75baaaac261201b22b21c6d2048 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-9:ℝ)*v 0 + (7:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (7:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (7:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (7:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 0)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 2-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 2-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 3-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 3-v 0)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 2-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 3-v 2)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 3-v 0)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 2)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 3-v 0)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 0-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m23
  simp only [cofactor,zero] at m23
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 3-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 3-v 5) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 2)=0 at m29
  unfold cofactor at m29
  have m31 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 0-v 0) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2)=0 at m31
  unfold cofactor at m31
  have m32 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 8)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 2-v 3)=0 at m33
  simp only [cofactor,zero] at m33
  have m35 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 3-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m37 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 2)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 5)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 0+v 2-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m42 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 0+v 0-v 0) (v 0+v 2-v 5) (v 0+v 3-v 5)=0 at m42
  simp only [cofactor,zero] at m42
  have m46 := minor real 1 2 5 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 3)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 0-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 2-v 3)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 3 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 3)=0 at m49
  simp only [cofactor,zero] at m49
  have c1 : ((-9:ℝ)*v 0 + (7:ℝ)*v 1) = 0 := by
    have vanishes : (414:ℝ)*(((-9:ℝ)*v 0 + (7:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (2139:ℝ)*m0 + (-1356:ℝ)*m1 + (-2766:ℝ)*m2 + (-1504:ℝ)*m3 + (-338:ℝ)*m4 + (1686:ℝ)*m5 + (-580:ℝ)*m6 + (2046:ℝ)*m7 + (-4006:ℝ)*m8 + (1962:ℝ)*m9 + (-92:ℝ)*m10 + (1992:ℝ)*m11 + (-3210:ℝ)*m12 + (108:ℝ)*m13 + (-2276:ℝ)*m14 + (8:ℝ)*m15 + (-1610:ℝ)*m16 + (1004:ℝ)*m17 + (1028:ℝ)*m18 + (-1648:ℝ)*m19 + (1042:ℝ)*m20 + (-5556:ℝ)*m21 + (-452:ℝ)*m22 + (876:ℝ)*m23 + (-230:ℝ)*m27 + (912:ℝ)*m28 + (460:ℝ)*m29 + (-460:ℝ)*m31 + (-598:ℝ)*m32 + (2162:ℝ)*m33 + (-690:ℝ)*m35 + (-690:ℝ)*m37 + (-1380:ℝ)*m38 + (690:ℝ)*m39 + (-1380:ℝ)*m40 + (690:ℝ)*m42 + (-276:ℝ)*m46 + (-23:ℝ)*m47 + (644:ℝ)*m48 + (1380:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (414:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (7:ℝ)*v 2) = 0 := by
    have vanishes : (138:ℝ)*(((-4:ℝ)*v 0 + (7:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (299:ℝ)*m0 + (-50:ℝ)*m1 + (-528:ℝ)*m2 + (-102:ℝ)*m3 + (-258:ℝ)*m4 + (340:ℝ)*m5 + (66:ℝ)*m6 + (27:ℝ)*m7 + (-559:ℝ)*m8 + (202:ℝ)*m9 + (207:ℝ)*m10 + (565:ℝ)*m11 + (-845:ℝ)*m12 + (212:ℝ)*m13 + (-395:ℝ)*m14 + (-354:ℝ)*m15 + (-322:ℝ)*m16 + (9:ℝ)*m17 + (396:ℝ)*m18 + (-331:ℝ)*m19 + (18:ℝ)*m20 + (-1121:ℝ)*m21 + (37:ℝ)*m22 + (199:ℝ)*m23 + (-46:ℝ)*m27 + (216:ℝ)*m28 + (92:ℝ)*m29 + (-92:ℝ)*m31 + (-23:ℝ)*m32 + (46:ℝ)*m33 + (-138:ℝ)*m35 + (-138:ℝ)*m37 + (-276:ℝ)*m38 + (138:ℝ)*m39 + (-276:ℝ)*m40 + (138:ℝ)*m42 + (138:ℝ)*m46 + (92:ℝ)*m47 + (322:ℝ)*m48 + (276:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (138:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (7:ℝ)*v 3) = 0 := by
    have vanishes : (828:ℝ)*(((-1:ℝ)*v 0 + (7:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (2622:ℝ)*m0 + (-1398:ℝ)*m1 + (-2514:ℝ)*m2 + (-2092:ℝ)*m3 + (-632:ℝ)*m4 + (1392:ℝ)*m5 + (596:ℝ)*m6 + (1605:ℝ)*m7 + (-3355:ℝ)*m8 + (1668:ℝ)*m9 + (-575:ℝ)*m10 + (1887:ℝ)*m11 + (-2181:ℝ)*m12 + (402:ℝ)*m13 + (-2801:ℝ)*m14 + (-328:ℝ)*m15 + (-1610:ℝ)*m16 + (857:ℝ)*m17 + (1322:ℝ)*m18 + (-1501:ℝ)*m19 + (748:ℝ)*m20 + (-5493:ℝ)*m21 + (-305:ℝ)*m22 + (309:ℝ)*m23 + (-230:ℝ)*m27 + (282:ℝ)*m28 + (460:ℝ)*m29 + (-460:ℝ)*m31 + (-598:ℝ)*m32 + (2162:ℝ)*m33 + (-690:ℝ)*m35 + (-690:ℝ)*m37 + (-1380:ℝ)*m38 + (690:ℝ)*m39 + (-1380:ℝ)*m40 + (690:ℝ)*m42 + (-276:ℝ)*m46 + (1426:ℝ)*m47 + (644:ℝ)*m48 + (1380:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (828:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (7:ℝ)*v 4) = 0 := by
    have vanishes : (276:ℝ)*(((-13:ℝ)*v 0 + (7:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (1702:ℝ)*m0 + (-1354:ℝ)*m1 + (-1122:ℝ)*m2 + (-740:ℝ)*m3 + (-508:ℝ)*m4 + (320:ℝ)*m5 + (100:ℝ)*m6 + (963:ℝ)*m7 + (-1369:ℝ)*m8 + (872:ℝ)*m9 + (299:ℝ)*m10 + (617:ℝ)*m11 + (-1051:ℝ)*m12 + (370:ℝ)*m13 + (-779:ℝ)*m14 + (-68:ℝ)*m15 + (-966:ℝ)*m16 + (643:ℝ)*m17 + (922:ℝ)*m18 + (-643:ℝ)*m19 + (320:ℝ)*m20 + (-2523:ℝ)*m21 + (-183:ℝ)*m22 + (443:ℝ)*m23 + (-138:ℝ)*m27 + (942:ℝ)*m28 + (276:ℝ)*m29 + (-276:ℝ)*m31 + (414:ℝ)*m32 + (138:ℝ)*m33 + (-414:ℝ)*m35 + (-414:ℝ)*m37 + (-828:ℝ)*m38 + (414:ℝ)*m39 + (-828:ℝ)*m40 + (414:ℝ)*m42 + (-552:ℝ)*m46 + (-690:ℝ)*m47 + (828:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (276:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
    have vanishes : (828:ℝ)*(((-3:ℝ)*v 0 + (7:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (-2760:ℝ)*m0 + (3618:ℝ)*m1 + (5478:ℝ)*m2 + (52:ℝ)*m3 + (-664:ℝ)*m4 + (-2964:ℝ)*m5 + (241:ℝ)*m6 + (-4929:ℝ)*m7 + (6343:ℝ)*m8 + (-3585:ℝ)*m9 + (-115:ℝ)*m10 + (-891:ℝ)*m11 + (2991:ℝ)*m12 + (1584:ℝ)*m13 + (2951:ℝ)*m14 + (-956:ℝ)*m15 + (1610:ℝ)*m16 + (-1643:ℝ)*m17 + (-164:ℝ)*m18 + (2287:ℝ)*m19 + (-2320:ℝ)*m20 + (6579:ℝ)*m21 + (1367:ℝ)*m22 + (-1803:ℝ)*m23 + (437:ℝ)*m27 + (-1758:ℝ)*m28 + (-874:ℝ)*m29 + (874:ℝ)*m31 + (-1472:ℝ)*m32 + (-920:ℝ)*m33 + (2760:ℝ)*m35 + (-138:ℝ)*m37 + (-276:ℝ)*m38 + (138:ℝ)*m39 + (-276:ℝ)*m40 + (138:ℝ)*m42 + (1104:ℝ)*m46 + (1058:ℝ)*m47 + (-644:ℝ)*m48 + (276:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (828:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram177
#print axioms Erdos132.NineIntegralGram177.spectrum
