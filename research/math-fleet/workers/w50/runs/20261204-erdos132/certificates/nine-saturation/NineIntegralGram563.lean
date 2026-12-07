import NineGramPencil

namespace Erdos132.NineIntegralGram563
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 563. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x821124361b4404194c89db4c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 4-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 1-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 5-v 0) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 5-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 5-v 5) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 5-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 5-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 5-v 5) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 5-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 3-v 1) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 3-v 1) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 1-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 3-v 1) (v 1+v 5-v 0) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 5-v 1)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 5-v 5) (v 1+v 0-v 5) (v 1+v 3-v 1) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 5-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 4-v 0) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 4-v 5) (v 2+v 1-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 4-v 0) (v 1+v 5-v 0) (v 2+v 0-v 3) (v 2+v 4-v 5) (v 2+v 5-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 5-v 5) (v 1+v 0-v 5) (v 1+v 4-v 0) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 4-v 5) (v 2+v 5-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 5-v 0) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 5-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 5-v 5) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 5-v 4) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 5-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m21 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 0) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 5-v 0) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 5-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 5-v 4) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 5-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 4-v 0) (v 2+v 1-v 4) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 3-v 0) (v 2+v 1-v 5)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 5-v 0) (v 2+v 1-v 4) (v 2+v 3-v 0) (v 2+v 5-v 1)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 5-v 5) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 5-v 4) (v 2+v 1-v 4) (v 2+v 3-v 0) (v 2+v 5-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 4) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 4-v 5) (v 2+v 1-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 5) (v 0+v 4-v 4) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 1+v 5-v 0) (v 2+v 1-v 4) (v 2+v 4-v 5) (v 2+v 5-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m33 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 3+v 0-v 2) (v 3+v 1-v 1) (v 3+v 3-v 8)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 4+v 0-v 4) (v 4+v 1-v 0) (v 4+v 4-v 8)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 4+v 0-v 4) (v 4+v 1-v 0) (v 4+v 1-v 4)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 5-v 0) (v 4+v 0-v 4) (v 4+v 1-v 0) (v 4+v 5-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 5 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 5-v 5) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 5-v 4) (v 4+v 0-v 4) (v 4+v 1-v 0) (v 4+v 5-v 1)=0 at m37
  simp only [cofactor,zero] at m37
  have m42 := minor real 1 2 5 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 5-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 5-v 0) (v 4+v 0-v 4) (v 4+v 1-v 4) (v 4+v 5-v 0)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 5 2 3 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 0) (v 4+v 1-v 0) (v 4+v 2-v 5) (v 4+v 4-v 8)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 5 2 3 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 5-v 0) (v 4+v 1-v 0) (v 4+v 2-v 5) (v 4+v 5-v 0)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have c1 : ((-4:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (1872:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-1470:ℝ)*m0 + (-136:ℝ)*m1 + (-357:ℝ)*m2 + (842:ℝ)*m3 + (3458:ℝ)*m4 + (199:ℝ)*m5 + (8825:ℝ)*m7 + (-8828:ℝ)*m8 + (-7072:ℝ)*m9 + (3491:ℝ)*m10 + (-2099:ℝ)*m11 + (4496:ℝ)*m12 + (2128:ℝ)*m13 + (-2937:ℝ)*m14 + (8528:ℝ)*m15 + (-6064:ℝ)*m16 + (9420:ℝ)*m17 + (11550:ℝ)*m18 + (-13024:ℝ)*m19 + (2451:ℝ)*m21 + (-468:ℝ)*m22 + (-2718:ℝ)*m23 + (585:ℝ)*m24 + (-3285:ℝ)*m25 + (468:ℝ)*m26 + (3018:ℝ)*m27 + (-351:ℝ)*m28 + (-468:ℝ)*m29 + (-494:ℝ)*m30 + (-390:ℝ)*m33 + (-1248:ℝ)*m34 + (-3432:ℝ)*m35 + (2808:ℝ)*m36 + (-4680:ℝ)*m42 + (936:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1872:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (1872:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (12810:ℝ)*m0 + (3787:ℝ)*m1 + (-1452:ℝ)*m2 + (-6992:ℝ)*m3 + (-9464:ℝ)*m4 + (-2932:ℝ)*m5 + (-16838:ℝ)*m7 + (31322:ℝ)*m8 + (15691:ℝ)*m9 + (-13880:ℝ)*m10 + (26888:ℝ)*m11 + (-18710:ℝ)*m12 + (-21781:ℝ)*m13 + (11136:ℝ)*m14 + (-4940:ℝ)*m15 + (12172:ℝ)*m16 + (-15432:ℝ)*m17 + (-11496:ℝ)*m18 + (24352:ℝ)*m19 + (-17598:ℝ)*m21 + (11952:ℝ)*m23 + (-4986:ℝ)*m25 + (-660:ℝ)*m27 + (-2860:ℝ)*m30 + (-2769:ℝ)*m33 + (-5070:ℝ)*m34 + (8112:ℝ)*m35 + (2808:ℝ)*m36 + (3744:ℝ)*m37 + (1872:ℝ)*m42 + (-702:ℝ)*m43 + (936:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1872:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (1872:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (21624:ℝ)*m0 + (6179:ℝ)*m1 + (-3948:ℝ)*m2 + (-10996:ℝ)*m3 + (-15184:ℝ)*m4 + (-5324:ℝ)*m5 + (-29149:ℝ)*m7 + (53734:ℝ)*m8 + (27287:ℝ)*m9 + (-24241:ℝ)*m10 + (45829:ℝ)*m11 + (-32074:ℝ)*m12 + (-36965:ℝ)*m13 + (18663:ℝ)*m14 + (-9412:ℝ)*m15 + (19556:ℝ)*m16 + (-24636:ℝ)*m17 + (-19140:ℝ)*m18 + (40784:ℝ)*m19 + (-30858:ℝ)*m21 + (20844:ℝ)*m23 + (-9198:ℝ)*m25 + (-816:ℝ)*m27 + (-3380:ℝ)*m30 + (-4719:ℝ)*m33 + (-8034:ℝ)*m34 + (16224:ℝ)*m35 + (2808:ℝ)*m36 + (7488:ℝ)*m37 + (3744:ℝ)*m42 + (702:ℝ)*m43 + (-936:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1872:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (1872:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (276:ℝ)*m0 + (-112:ℝ)*m1 + (2163:ℝ)*m2 + (-1330:ℝ)*m3 + (-910:ℝ)*m4 + (391:ℝ)*m5 + (-826:ℝ)*m7 + (1732:ℝ)*m8 + (1196:ℝ)*m9 + (-1750:ℝ)*m10 + (1162:ℝ)*m11 + (-592:ℝ)*m12 + (-560:ℝ)*m13 + (-354:ℝ)*m14 + (416:ℝ)*m15 + (-1360:ℝ)*m16 + (2472:ℝ)*m17 + (138:ℝ)*m18 + (176:ℝ)*m19 + (-645:ℝ)*m21 + (-468:ℝ)*m22 + (198:ℝ)*m23 + (585:ℝ)*m24 + (-909:ℝ)*m25 + (468:ℝ)*m26 + (462:ℝ)*m27 + (-351:ℝ)*m28 + (-468:ℝ)*m29 + (130:ℝ)*m30 + (-156:ℝ)*m33 + (624:ℝ)*m34 + (-2496:ℝ)*m35 + (-1872:ℝ)*m42 + (936:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1872:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-7:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (1872:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (26934:ℝ)*m0 + (8126:ℝ)*m1 + (-6837:ℝ)*m2 + (-13630:ℝ)*m3 + (-16198:ℝ)*m4 + (-6713:ℝ)*m5 + (-27733:ℝ)*m7 + (60292:ℝ)*m8 + (27326:ℝ)*m9 + (-27559:ℝ)*m10 + (58111:ℝ)*m11 + (-36976:ℝ)*m12 + (-46418:ℝ)*m13 + (21309:ℝ)*m14 + (-2704:ℝ)*m15 + (21152:ℝ)*m16 + (-24060:ℝ)*m17 + (-12858:ℝ)*m18 + (39680:ℝ)*m19 + (-37725:ℝ)*m21 + (-468:ℝ)*m22 + (24282:ℝ)*m23 + (585:ℝ)*m24 + (-15813:ℝ)*m25 + (468:ℝ)*m26 + (2370:ℝ)*m27 + (-351:ℝ)*m28 + (-468:ℝ)*m29 + (-6110:ℝ)*m30 + (-6708:ℝ)*m33 + (-12480:ℝ)*m34 + (21840:ℝ)*m35 + (5616:ℝ)*m36 + (11232:ℝ)*m37 + (3744:ℝ)*m42 + (936:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1872:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram563
#print axioms Erdos132.NineIntegralGram563.spectrum
