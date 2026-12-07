import NineGramPencil

namespace Erdos132.NineIntegralGram336
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 336. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x10b82301c2e18a11142cd663288 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-9:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-13:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 1-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 4-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 1-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 1-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 3-v 3) (v 2+v 4-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 2) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 3-v 3) (v 2+v 1-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 3-v 3) (v 2+v 3-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 1-v 2) (v 1+v 0-v 5) (v 1+v 4-v 2) (v 1+v 1-v 4) (v 2+v 0-v 1) (v 2+v 4-v 1) (v 2+v 1-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 4-v 2) (v 1+v 3-v 1) (v 2+v 0-v 1) (v 2+v 4-v 1) (v 2+v 3-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 4) (v 2+v 1-v 0) (v 2+v 1-v 4) (v 2+v 3-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 2+v 1-v 0) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 1-v 4) (v 2+v 1-v 0) (v 2+v 1-v 4) (v 2+v 1-v 4)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 1) (v 2+v 1-v 0) (v 2+v 1-v 4) (v 2+v 3-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 1-v 0) (v 2+v 3-v 3) (v 2+v 4-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 1-v 4) (v 2+v 1-v 0) (v 2+v 3-v 3) (v 2+v 1-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 3-v 1) (v 2+v 1-v 0) (v 2+v 3-v 3) (v 2+v 3-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 4) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 1-v 4) (v 2+v 1-v 0) (v 2+v 4-v 1) (v 2+v 1-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 1) (v 0+v 1-v 3) (v 0+v 4-v 4) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 4-v 4) (v 1+v 1-v 1) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 1-v 4) (v 2+v 3-v 3) (v 2+v 4-v 1)=0 at m28
  unfold cofactor at m28
  have m36 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 1-v 8)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 1+v 3-v 4) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 3-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 1+v 4-v 2) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 4-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 1+v 1-v 4) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 1-v 3)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 2-v 0) (v 1+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 3-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 3-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m41
  simp only [cofactor,zero] at m41
  have m44 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4)=0 at m44
  simp only [cofactor,zero] at m44
  have m51 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 4) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 1-v 8)=0 at m51
  simp only [cofactor,zero] at m51
  have c1 : ((-7:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (96:ℝ)*(((-7:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (-959:ℝ)*m0 + (-132:ℝ)*m1 + (2756:ℝ)*m2 + (-2243:ℝ)*m3 + (-2111:ℝ)*m4 + (3648:ℝ)*m5 + (-1901:ℝ)*m6 + (-2440:ℝ)*m7 + (1222:ℝ)*m8 + (2914:ℝ)*m9 + (-2158:ℝ)*m10 + (-2074:ℝ)*m11 + (-2280:ℝ)*m12 + (672:ℝ)*m13 + (4258:ℝ)*m14 + (-426:ℝ)*m15 + (336:ℝ)*m16 + (-4012:ℝ)*m17 + (-1741:ℝ)*m18 + (-380:ℝ)*m19 + (-1336:ℝ)*m20 + (-1342:ℝ)*m21 + (-782:ℝ)*m22 + (660:ℝ)*m23 + (-610:ℝ)*m24 + (-782:ℝ)*m25 + (1246:ℝ)*m26 + (2804:ℝ)*m27 + (132:ℝ)*m28 + (540:ℝ)*m36 + (220:ℝ)*m37 + (-88:ℝ)*m38 + (-628:ℝ)*m39 + (-848:ℝ)*m40 + (-132:ℝ)*m41 + (132:ℝ)*m44 + (-72:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-9:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (96:ℝ)*(((-9:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-1081:ℝ)*m0 + (-156:ℝ)*m1 + (2908:ℝ)*m2 + (-2389:ℝ)*m3 + (-2233:ℝ)*m4 + (4032:ℝ)*m5 + (-2299:ℝ)*m6 + (-2744:ℝ)*m7 + (1514:ℝ)*m8 + (3374:ℝ)*m9 + (-2690:ℝ)*m10 + (-2486:ℝ)*m11 + (-2520:ℝ)*m12 + (480:ℝ)*m13 + (4718:ℝ)*m14 + (-294:ℝ)*m15 + (240:ℝ)*m16 + (-4532:ℝ)*m17 + (-2075:ℝ)*m18 + (-484:ℝ)*m19 + (-1544:ℝ)*m20 + (-1586:ℝ)*m21 + (-994:ℝ)*m22 + (780:ℝ)*m23 + (-686:ℝ)*m24 + (-994:ℝ)*m25 + (1490:ℝ)*m26 + (3244:ℝ)*m27 + (156:ℝ)*m28 + (708:ℝ)*m36 + (260:ℝ)*m37 + (-104:ℝ)*m38 + (-812:ℝ)*m39 + (-1072:ℝ)*m40 + (-156:ℝ)*m41 + (156:ℝ)*m44 + (-120:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (96:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (-331:ℝ)*m0 + (-84:ℝ)*m1 + (1108:ℝ)*m2 + (-991:ℝ)*m3 + (-907:ℝ)*m4 + (1536:ℝ)*m5 + (-913:ℝ)*m6 + (-1064:ℝ)*m7 + (638:ℝ)*m8 + (1226:ℝ)*m9 + (-902:ℝ)*m10 + (-1058:ℝ)*m11 + (-1032:ℝ)*m12 + (96:ℝ)*m13 + (1610:ℝ)*m14 + (78:ℝ)*m15 + (144:ℝ)*m16 + (-1436:ℝ)*m17 + (-881:ℝ)*m18 + (-172:ℝ)*m19 + (-728:ℝ)*m20 + (-662:ℝ)*m21 + (-358:ℝ)*m22 + (-156:ℝ)*m23 + (-266:ℝ)*m24 + (-358:ℝ)*m25 + (374:ℝ)*m26 + (1156:ℝ)*m27 + (84:ℝ)*m28 + (204:ℝ)*m36 + (140:ℝ)*m37 + (-56:ℝ)*m38 + (-260:ℝ)*m39 + (-400:ℝ)*m40 + (-84:ℝ)*m41 + (84:ℝ)*m44 + (24:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (96:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-17:ℝ)*m0 + (-60:ℝ)*m1 + (-196:ℝ)*m2 + (115:ℝ)*m3 + (175:ℝ)*m4 + (61:ℝ)*m6 + (8:ℝ)*m7 + (-38:ℝ)*m8 + (-2:ℝ)*m9 + (206:ℝ)*m10 + (-70:ℝ)*m11 + (-24:ℝ)*m12 + (-96:ℝ)*m13 + (-2:ℝ)*m14 + (-54:ℝ)*m15 + (48:ℝ)*m16 + (-148:ℝ)*m17 + (29:ℝ)*m18 + (-68:ℝ)*m19 + (56:ℝ)*m20 + (158:ℝ)*m21 + (-146:ℝ)*m22 + (108:ℝ)*m23 + (194:ℝ)*m24 + (-146:ℝ)*m25 + (-62:ℝ)*m26 + (-52:ℝ)*m27 + (60:ℝ)*m28 + (36:ℝ)*m36 + (100:ℝ)*m37 + (-40:ℝ)*m38 + (-76:ℝ)*m39 + (-176:ℝ)*m40 + (-60:ℝ)*m41 + (60:ℝ)*m44 + (72:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-13:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (32:ℝ)*(((-13:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (-523:ℝ)*m0 + (44:ℝ)*m1 + (1556:ℝ)*m2 + (-1119:ℝ)*m3 + (-1163:ℝ)*m4 + (1728:ℝ)*m5 + (-1169:ℝ)*m6 + (-1192:ℝ)*m7 + (638:ℝ)*m8 + (1482:ℝ)*m9 + (-1222:ℝ)*m10 + (-1122:ℝ)*m11 + (-1160:ℝ)*m12 + (288:ℝ)*m13 + (2058:ℝ)*m14 + (-50:ℝ)*m15 + (144:ℝ)*m16 + (-1820:ℝ)*m17 + (-881:ℝ)*m18 + (-172:ℝ)*m19 + (-792:ℝ)*m20 + (-854:ℝ)*m21 + (-358:ℝ)*m22 + (36:ℝ)*m23 + (-458:ℝ)*m24 + (-358:ℝ)*m25 + (630:ℝ)*m26 + (1412:ℝ)*m27 + (84:ℝ)*m28 + (332:ℝ)*m36 + (140:ℝ)*m37 + (-56:ℝ)*m38 + (-388:ℝ)*m39 + (-400:ℝ)*m40 + (-84:ℝ)*m41 + (84:ℝ)*m44 + (-104:ℝ)*m51
    by_contra bad
    exact (mul_ne_zero (by norm_num : (32:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram336
#print axioms Erdos132.NineIntegralGram336.spectrum
