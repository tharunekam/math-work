import NineGramPencil

namespace Erdos132.NineIntegralGram156
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 156. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d04930d864b6084416ec41b408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 4) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 0+v 0-v 5) (v 0+v 1-v 2) (v 0+v 0-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 0+v 0-v 5) (v 0+v 1-v 2) (v 0+v 2-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 0+v 0-v 5) (v 0+v 1-v 2) (v 0+v 3-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 0+v 0-v 5) (v 0+v 1-v 2) (v 0+v 3-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 5) (v 0+v 1-v 2) (v 0+v 0-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 0+v 0-v 5) (v 0+v 1-v 2) (v 0+v 2-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 2-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 3-v 1) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 3-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 3-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 0-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 2-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 1) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 0+v 3-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 0+v 3-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 0+v 0-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 1+v 2-v 3) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 0+v 2-v 3)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 1+v 3-v 0) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 0+v 3-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 1+v 0-v 3) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 0+v 0-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 1+v 2-v 3) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 0+v 2-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 0+v 0-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 2-v 3) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 0+v 2-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 3-v 1) (v 0+v 1-v 2) (v 0+v 0-v 8) (v 0+v 3-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 0+v 1-v 2) (v 0+v 0-v 8) (v 0+v 3-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 4) (v 0+v 0-v 5) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 0+v 1-v 2) (v 0+v 0-v 8) (v 0+v 0-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 1) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 0-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 2-v 3) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 2-v 3)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 3-v 0) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 3-v 3)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 3) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 0-v 3) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 0-v 0)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 3) (v 0+v 3-v 1) (v 1+v 2-v 0) (v 1+v 3-v 1) (v 1+v 3-v 0) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 3-v 3)=0 at m30
  unfold cofactor at m30
  have m31 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 3-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 3-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 0) (v 2+v 2-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 3+v 0-v 3) (v 3+v 1-v 1) (v 3+v 3-v 8)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 3) (v 3+v 1-v 1) (v 3+v 3-v 2)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 3-v 1) (v 3+v 0-v 3) (v 3+v 0-v 1) (v 3+v 3-v 8)=0 at m38
  simp only [cofactor,zero] at m38
  have m45 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 3) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 2-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 2-v 2)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 3+v 0-v 3) (v 3+v 0-v 1) (v 3+v 3-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have c1 : ((-7:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (336:ℝ)*(((-7:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (350:ℝ)*m0 + (-3558:ℝ)*m1 + (3558:ℝ)*m2 + (28:ℝ)*m3 + (-3950:ℝ)*m4 + (4174:ℝ)*m5 + (3026:ℝ)*m6 + (-420:ℝ)*m7 + (-1121:ℝ)*m8 + (1905:ℝ)*m9 + (-3110:ℝ)*m10 + (-1441:ℝ)*m11 + (3584:ℝ)*m12 + (-588:ℝ)*m13 + (-4290:ℝ)*m14 + (-8071:ℝ)*m15 + (-4715:ℝ)*m16 + (9708:ℝ)*m17 + (-206:ℝ)*m18 + (1424:ℝ)*m19 + (-3141:ℝ)*m21 + (-315:ℝ)*m22 + (2756:ℝ)*m23 + (-2632:ℝ)*m24 + (987:ℝ)*m25 + (-1687:ℝ)*m26 + (-630:ℝ)*m27 + (-672:ℝ)*m28 + (1306:ℝ)*m29 + (588:ℝ)*m30 + (-252:ℝ)*m31 + (-2310:ℝ)*m32 + (952:ℝ)*m33 + (854:ℝ)*m34 + (-588:ℝ)*m35 + (224:ℝ)*m36 + (-392:ℝ)*m37 + (336:ℝ)*m38 + (-126:ℝ)*m45 + (168:ℝ)*m46 + (-168:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (336:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (336:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-154:ℝ)*m0 + (-278:ℝ)*m1 + (278:ℝ)*m2 + (364:ℝ)*m3 + (2:ℝ)*m4 + (222:ℝ)*m5 + (82:ℝ)*m6 + (-84:ℝ)*m7 + (-321:ℝ)*m8 + (-239:ℝ)*m9 + (170:ℝ)*m10 + (895:ℝ)*m11 + (-3248:ℝ)*m12 + (-2212:ℝ)*m13 + (5158:ℝ)*m14 + (5257:ℝ)*m15 + (3973:ℝ)*m16 + (-7468:ℝ)*m17 + (906:ℝ)*m18 + (-1368:ℝ)*m19 + (-485:ℝ)*m21 + (21:ℝ)*m22 + (-572:ℝ)*m23 + (56:ℝ)*m24 + (-21:ℝ)*m25 + (-7:ℝ)*m26 + (42:ℝ)*m27 + (570:ℝ)*m29 + (-84:ℝ)*m30 + (84:ℝ)*m31 + (-630:ℝ)*m32 + (280:ℝ)*m33 + (-154:ℝ)*m34 + (84:ℝ)*m35 + (224:ℝ)*m36 + (-392:ℝ)*m37 + (336:ℝ)*m38 + (378:ℝ)*m45 + (-504:ℝ)*m46 + (-168:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (336:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (336:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (98:ℝ)*m0 + (-650:ℝ)*m1 + (650:ℝ)*m2 + (-476:ℝ)*m3 + (-706:ℝ)*m4 + (930:ℝ)*m5 + (286:ℝ)*m6 + (420:ℝ)*m7 + (-87:ℝ)*m8 + (199:ℝ)*m9 + (-202:ℝ)*m10 + (-515:ℝ)*m11 + (112:ℝ)*m12 + (-280:ℝ)*m13 + (346:ℝ)*m14 + (91:ℝ)*m15 + (415:ℝ)*m16 + (-556:ℝ)*m17 + (306:ℝ)*m18 + (-96:ℝ)*m19 + (-407:ℝ)*m21 + (-21:ℝ)*m22 + (232:ℝ)*m23 + (224:ℝ)*m24 + (-147:ℝ)*m25 + (-49:ℝ)*m26 + (126:ℝ)*m27 + (222:ℝ)*m29 + (84:ℝ)*m30 + (252:ℝ)*m31 + (-714:ℝ)*m32 + (-56:ℝ)*m33 + (-70:ℝ)*m34 + (-84:ℝ)*m35 + (224:ℝ)*m36 + (-56:ℝ)*m37 + (-336:ℝ)*m38 + (126:ℝ)*m45 + (-168:ℝ)*m46 + (168:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (336:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (336:ℝ)*(((-9:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (266:ℝ)*m0 + (-2482:ℝ)*m1 + (2482:ℝ)*m2 + (868:ℝ)*m3 + (-2874:ℝ)*m4 + (2762:ℝ)*m5 + (2454:ℝ)*m6 + (-1260:ℝ)*m7 + (-835:ℝ)*m8 + (1619:ℝ)*m9 + (-2706:ℝ)*m10 + (-1671:ℝ)*m11 + (4032:ℝ)*m12 + (112:ℝ)*m13 + (-5374:ℝ)*m14 + (-8673:ℝ)*m15 + (-5741:ℝ)*m16 + (10708:ℝ)*m17 + (-286:ℝ)*m18 + (1840:ℝ)*m19 + (-2635:ℝ)*m21 + (-273:ℝ)*m22 + (2376:ℝ)*m23 + (-2800:ℝ)*m24 + (1113:ℝ)*m25 + (-1645:ℝ)*m26 + (-714:ℝ)*m27 + (-672:ℝ)*m28 + (1478:ℝ)*m29 + (420:ℝ)*m30 + (-420:ℝ)*m31 + (-2226:ℝ)*m32 + (1288:ℝ)*m33 + (770:ℝ)*m34 + (-420:ℝ)*m35 + (224:ℝ)*m36 + (-728:ℝ)*m37 + (1008:ℝ)*m38 + (-378:ℝ)*m45 + (504:ℝ)*m46 + (-504:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (336:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (336:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (84:ℝ)*m0 + (-1318:ℝ)*m1 + (1318:ℝ)*m2 + (252:ℝ)*m3 + (-1402:ℝ)*m4 + (1486:ℝ)*m5 + (1150:ℝ)*m6 + (-336:ℝ)*m7 + (-491:ℝ)*m8 + (659:ℝ)*m9 + (-1150:ℝ)*m10 + (-1049:ℝ)*m11 + (2464:ℝ)*m12 + (364:ℝ)*m13 + (-3268:ℝ)*m14 + (-5075:ℝ)*m15 + (-3063:ℝ)*m16 + (6082:ℝ)*m17 + (-374:ℝ)*m18 + (1130:ℝ)*m19 + (-1237:ℝ)*m21 + (-147:ℝ)*m22 + (1216:ℝ)*m23 + (-1428:ℝ)*m24 + (567:ℝ)*m25 + (-819:ℝ)*m26 + (-378:ℝ)*m27 + (-336:ℝ)*m28 + (802:ℝ)*m29 + (252:ℝ)*m30 + (-252:ℝ)*m31 + (-798:ℝ)*m32 + (504:ℝ)*m33 + (462:ℝ)*m34 + (-252:ℝ)*m35 + (-168:ℝ)*m37 + (336:ℝ)*m38 + (-168:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (336:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram156
#print axioms Erdos132.NineIntegralGram156.spectrum
