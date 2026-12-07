import NineGramPencil

namespace Erdos132.NineIntegralGram160
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 160. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x11b81b01a4e26d4aa38888a3408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz4 : v 4 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 6) (by decide))
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 0+v 0-v 1) (v 0+v 1-v 5) (v 0+v 2-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 0+v 0-v 1) (v 0+v 1-v 5) (v 0+v 3-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 0+v 0-v 1) (v 0+v 1-v 5) (v 0+v 4-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 0+v 0-v 1) (v 0+v 1-v 5) (v 0+v 2-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 0+v 0-v 1) (v 0+v 1-v 5) (v 0+v 4-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 3-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 4) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 2-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 0+v 0-v 1) (v 0+v 3-v 3) (v 0+v 4-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 4) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 0+v 0-v 1) (v 0+v 3-v 3) (v 0+v 2-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 0+v 0-v 1) (v 0+v 3-v 3) (v 0+v 4-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 4-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m15 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 0+v 1-v 5) (v 0+v 2-v 4) (v 0+v 2-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m17 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 2-v 4) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 0+v 2-v 4) (v 0+v 3-v 3) (v 0+v 2-v 2)=0 at m17
  unfold cofactor at m17
  have m19 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 2) (v 2+v 1-v 4) (v 2+v 2-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 1+v 0-v 0) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 2+v 0-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 0-v 4) (v 2+v 3-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 3) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 4) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 0-v 2) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 2-v 4) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 2+v 0-v 2) (v 2+v 3-v 0) (v 2+v 2-v 3)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 2 3 4
  change cofactor (v 0+v 1-v 0) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 2+v 1-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8)=0 at m31
  simp only [cofactor,zero] at m31
  have m33 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 0) (v 0+v 0-v 1) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 2+v 1-v 4) (v 2+v 0-v 4) (v 2+v 2-v 3)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 2 4 5
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 2 4 6
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 2 4 7
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 2-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m39 := minor real 1 2 4 4 5 6
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 4 5 7
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 2-v 4) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 2-v 3)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 4 5 8
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 3+v 0-v 4) (v 3+v 2-v 0) (v 3+v 3-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 4 5 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 3+v 0-v 4) (v 3+v 2-v 0) (v 3+v 4-v 0)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 4 7 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 2-v 3) (v 2+v 0-v 4) (v 2+v 2-v 3) (v 2+v 2-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (192:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 4) = 0 := by
      linear_combination (-438:ℝ)*m2 + (-1022:ℝ)*m3 + (292:ℝ)*m4 + (876:ℝ)*m5 + (8:ℝ)*m6 + (614:ℝ)*m7 + (38:ℝ)*m8 + (-204:ℝ)*m9 + (316:ℝ)*m10 + (-245:ℝ)*m11 + (-584:ℝ)*m15 + (1176:ℝ)*m17 + (300:ℝ)*m19 + (-1224:ℝ)*m20 + (672:ℝ)*m21 + (-272:ℝ)*m24 + (1312:ℝ)*m25 + (-862:ℝ)*m26 + (-354:ℝ)*m27 + (-40:ℝ)*m28 + (274:ℝ)*m29 + (-1602:ℝ)*m30 + (-292:ℝ)*m31 + (584:ℝ)*m33 + (-1324:ℝ)*m34 + (-484:ℝ)*m35 + (1176:ℝ)*m36 + (-168:ℝ)*m39 + (504:ℝ)*m40 + (504:ℝ)*m41 + (-216:ℝ)*m42 + (288:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (576:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 4) = 0 := by
      linear_combination (-2742:ℝ)*m2 + (-6398:ℝ)*m3 + (1828:ℝ)*m4 + (5484:ℝ)*m5 + (-928:ℝ)*m6 + (4394:ℝ)*m7 + (206:ℝ)*m8 + (-1644:ℝ)*m9 + (1252:ℝ)*m10 + (-1079:ℝ)*m11 + (-3656:ℝ)*m15 + (6888:ℝ)*m17 + (924:ℝ)*m19 + (-5584:ℝ)*m20 + (2576:ℝ)*m21 + (-2072:ℝ)*m24 + (6904:ℝ)*m25 + (-5098:ℝ)*m26 + (-1542:ℝ)*m27 + (-352:ℝ)*m28 + (1438:ℝ)*m29 + (-8286:ℝ)*m30 + (-1828:ℝ)*m31 + (3656:ℝ)*m33 + (-7044:ℝ)*m34 + (-2196:ℝ)*m35 + (6744:ℝ)*m36 + (-984:ℝ)*m39 + (3024:ℝ)*m40 + (2880:ℝ)*m41 + (-1296:ℝ)*m42 + (1728:ℝ)*m43 + (288:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (576:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (576:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 4) = 0 := by
      linear_combination (462:ℝ)*m2 + (1078:ℝ)*m3 + (-308:ℝ)*m4 + (-924:ℝ)*m5 + (-88:ℝ)*m6 + (-418:ℝ)*m7 + (-790:ℝ)*m8 + (1560:ℝ)*m9 + (88:ℝ)*m10 + (835:ℝ)*m11 + (616:ℝ)*m15 + (-168:ℝ)*m17 + (-12:ℝ)*m19 + (-352:ℝ)*m20 + (1040:ℝ)*m21 + (-176:ℝ)*m24 + (-848:ℝ)*m25 + (1394:ℝ)*m26 + (222:ℝ)*m27 + (488:ℝ)*m28 + (-1094:ℝ)*m29 + (102:ℝ)*m30 + (308:ℝ)*m31 + (-616:ℝ)*m33 + (228:ℝ)*m34 + (36:ℝ)*m35 + (-312:ℝ)*m36 + (24:ℝ)*m39 + (-144:ℝ)*m41 + (288:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (576:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c4 : ((-4:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (144:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 4) = 0 := by
      linear_combination (-177:ℝ)*m2 + (-413:ℝ)*m3 + (118:ℝ)*m4 + (354:ℝ)*m5 + (-136:ℝ)*m6 + (326:ℝ)*m7 + (-109:ℝ)*m8 + (165:ℝ)*m9 + (163:ℝ)*m10 + (46:ℝ)*m11 + (-236:ℝ)*m15 + (840:ℝ)*m17 + (6:ℝ)*m19 + (-814:ℝ)*m20 + (812:ℝ)*m21 + (-272:ℝ)*m24 + (604:ℝ)*m25 + (-364:ℝ)*m26 + (-192:ℝ)*m27 + (116:ℝ)*m28 + (-110:ℝ)*m29 + (-942:ℝ)*m30 + (-118:ℝ)*m31 + (236:ℝ)*m33 + (-816:ℝ)*m34 + (-234:ℝ)*m35 + (804:ℝ)*m36 + (-120:ℝ)*m39 + (378:ℝ)*m40 + (342:ℝ)*m41 + (-162:ℝ)*m42 + (216:ℝ)*m43 + (72:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (192:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 4) = 0 := by
      linear_combination (-72:ℝ)*m1 + (-534:ℝ)*m2 + (-1310:ℝ)*m3 + (376:ℝ)*m4 + (1152:ℝ)*m5 + (-40:ℝ)*m6 + (710:ℝ)*m7 + (38:ℝ)*m8 + (-324:ℝ)*m9 + (388:ℝ)*m10 + (-293:ℝ)*m11 + (-776:ℝ)*m15 + (1176:ℝ)*m17 + (372:ℝ)*m19 + (-1184:ℝ)*m20 + (352:ℝ)*m21 + (-72:ℝ)*m22 + (24:ℝ)*m23 + (-224:ℝ)*m24 + (1456:ℝ)*m25 + (-958:ℝ)*m26 + (-450:ℝ)*m27 + (-88:ℝ)*m28 + (370:ℝ)*m29 + (-1698:ℝ)*m30 + (-388:ℝ)*m31 + (776:ℝ)*m33 + (-1388:ℝ)*m34 + (-548:ℝ)*m35 + (1176:ℝ)*m36 + (-168:ℝ)*m39 + (504:ℝ)*m40 + (504:ℝ)*m41 + (-216:ℝ)*m42 + (288:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram160
#print axioms Erdos132.NineIntegralGram160.spectrum
