import NineGramPencil

namespace Erdos132.NineIntegralGram169
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 169. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6dc6dd85ca5c761b61263363408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (13:ℝ)*v 1) = 0 ∧
    ((-12:ℝ)*v 0 + (13:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (13:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (13:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz4 : v 4 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 6) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 0-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 2-v 3)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 3-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 4-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 5-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 0+v 1-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 2-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 4-v 1) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 4-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 5-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 5-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 0-v 5) (v 1+v 1-v 4) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 1-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 2-v 1) (v 1+v 3-v 4) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 3-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 1) (v 1+v 0-v 3) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 4-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 2-v 1) (v 1+v 5-v 3) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 5-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 2-v 1) (v 1+v 1-v 4) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 1-v 3)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 1) (v 1+v 0-v 3) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 4-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 3-v 4) (v 1+v 5-v 3) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 5-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 3-v 4) (v 1+v 1-v 4) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 1-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 1) (v 0+v 5-v 4) (v 1+v 0-v 3) (v 1+v 4-v 5) (v 1+v 5-v 3) (v 0+v 0-v 4) (v 0+v 4-v 5) (v 0+v 5-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 1) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 4-v 5) (v 1+v 1-v 4) (v 0+v 0-v 4) (v 0+v 4-v 5) (v 0+v 1-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 4) (v 0+v 1-v 5) (v 1+v 0-v 3) (v 1+v 5-v 3) (v 1+v 1-v 4) (v 0+v 0-v 4) (v 0+v 5-v 4) (v 0+v 1-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 4) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 0+v 1-v 5) (v 0+v 0-v 8) (v 0+v 2-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 0+v 1-v 5) (v 0+v 0-v 8) (v 0+v 3-v 1)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 4) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 0+v 1-v 5) (v 0+v 0-v 8) (v 0+v 4-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 4) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 5-v 3) (v 0+v 1-v 5) (v 0+v 0-v 8) (v 0+v 5-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 4) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 1+v 1-v 4) (v 0+v 1-v 5) (v 0+v 0-v 8) (v 0+v 1-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 3-v 4) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 3-v 1)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 5-v 3) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 5-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 1-v 4) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 1-v 3)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 4-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 5-v 3) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 5-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 1-v 4) (v 0+v 1-v 5) (v 0+v 3-v 1) (v 0+v 1-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 1) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 5-v 3) (v 0+v 1-v 5) (v 0+v 4-v 5) (v 0+v 5-v 4)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 3) (v 0+v 4-v 1) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 1-v 4) (v 0+v 1-v 5) (v 0+v 4-v 5) (v 0+v 1-v 3)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 3-v 4) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 1)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 4-v 1) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 4-v 5) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 5)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 5-v 4) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 5-v 3) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 5-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m39 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 2-v 1) (v 0+v 3-v 1) (v 0+v 5-v 4) (v 1+v 2-v 1) (v 1+v 3-v 4) (v 1+v 5-v 3) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 5-v 4)=0 at m39
  unfold cofactor at m39
  have m41 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 3-v 1)=0 at m41
  simp only [cofactor,zero] at m41
  have m49 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 3-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c1 : ((-7:ℝ)*v 0 + (13:ℝ)*v 1) = 0 := by
    have vanishes : (1080:ℝ)*(((-7:ℝ)*v 0 + (13:ℝ)*v 1)*v 0*v 4) = 0 := by
      linear_combination (-2160:ℝ)*m0 + (458:ℝ)*m1 + (-3400:ℝ)*m2 + (196:ℝ)*m3 + (2708:ℝ)*m4 + (3250:ℝ)*m5 + (863:ℝ)*m6 + (333:ℝ)*m7 + (-3467:ℝ)*m8 + (-468:ℝ)*m9 + (-1581:ℝ)*m10 + (-300:ℝ)*m11 + (810:ℝ)*m12 + (2164:ℝ)*m13 + (863:ℝ)*m14 + (-1410:ℝ)*m15 + (144:ℝ)*m16 + (-1817:ℝ)*m17 + (-3412:ℝ)*m18 + (-1067:ℝ)*m19 + (1680:ℝ)*m20 + (405:ℝ)*m21 + (1717:ℝ)*m22 + (-1167:ℝ)*m23 + (-428:ℝ)*m24 + (581:ℝ)*m25 + (-810:ℝ)*m26 + (-916:ℝ)*m28 + (405:ℝ)*m29 + (2430:ℝ)*m30 + (3532:ℝ)*m31 + (1493:ℝ)*m32 + (916:ℝ)*m33 + (-93:ℝ)*m34 + (510:ℝ)*m35 + (-810:ℝ)*m36 + (1248:ℝ)*m37 + (1620:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1080:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c2 : ((-12:ℝ)*v 0 + (13:ℝ)*v 2) = 0 := by
    have vanishes : (22680:ℝ)*(((-12:ℝ)*v 0 + (13:ℝ)*v 2)*v 0*v 4) = 0 := by
      linear_combination (-56700:ℝ)*m0 + (-490252:ℝ)*m1 + (-151390:ℝ)*m2 + (525106:ℝ)*m3 + (-404572:ℝ)*m4 + (266890:ℝ)*m5 + (-147487:ℝ)*m6 + (-722187:ℝ)*m7 + (698023:ℝ)*m8 + (-337428:ℝ)*m9 + (395679:ℝ)*m10 + (-506100:ℝ)*m11 + (95850:ℝ)*m12 + (-1145396:ℝ)*m13 + (-67:ℝ)*m14 + (-848310:ℝ)*m15 + (-916776:ℝ)*m16 + (-407507:ℝ)*m17 + (1457708:ℝ)*m18 + (-142607:ℝ)*m19 + (-644250:ℝ)*m20 + (342765:ℝ)*m21 + (-347363:ℝ)*m22 + (-97197:ℝ)*m23 + (182842:ℝ)*m24 + (286571:ℝ)*m25 + (-980370:ℝ)*m26 + (589680:ℝ)*m27 + (243404:ℝ)*m28 + (637605:ℝ)*m29 + (-821610:ℝ)*m30 + (-75908:ℝ)*m31 + (-516757:ℝ)*m32 + (-243404:ℝ)*m33 + (-347133:ℝ)*m34 + (-115410:ℝ)*m35 + (-390690:ℝ)*m36 + (-607152:ℝ)*m37 + (-589680:ℝ)*m39 + (294840:ℝ)*m41 + (-68040:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (22680:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (13:ℝ)*v 3) = 0 := by
    have vanishes : (11340:ℝ)*(((-1:ℝ)*v 0 + (13:ℝ)*v 3)*v 0*v 4) = 0 := by
      linear_combination (28350:ℝ)*m0 + (973:ℝ)*m1 + (-48845:ℝ)*m2 + (-2059:ℝ)*m3 + (27748:ℝ)*m4 + (2015:ℝ)*m5 + (-18602:ℝ)*m6 + (56718:ℝ)*m7 + (-41542:ℝ)*m8 + (47502:ℝ)*m9 + (12624:ℝ)*m10 + (53760:ℝ)*m11 + (-39150:ℝ)*m12 + (55454:ℝ)*m13 + (-18602:ℝ)*m14 + (34350:ℝ)*m15 + (93114:ℝ)*m16 + (13778:ℝ)*m17 + (-108962:ℝ)*m18 + (-4792:ℝ)*m19 + (52050:ℝ)*m20 + (-19575:ℝ)*m21 + (62057:ℝ)*m22 + (7863:ℝ)*m23 + (-9508:ℝ)*m24 + (-77369:ℝ)*m25 + (39150:ℝ)*m26 + (-1946:ℝ)*m28 + (-19575:ℝ)*m29 + (107190:ℝ)*m30 + (-30478:ℝ)*m31 + (54883:ℝ)*m32 + (1946:ℝ)*m33 + (69807:ℝ)*m34 + (14610:ℝ)*m35 + (39150:ℝ)*m36 + (53508:ℝ)*m37 + (34020:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (11340:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (13:ℝ)*v 4) = 0 := by
    have vanishes : (648:ℝ)*(((-3:ℝ)*v 0 + (13:ℝ)*v 4)*v 0*v 4) = 0 := by
      linear_combination (648:ℝ)*m0 + (692:ℝ)*m1 + (-3166:ℝ)*m2 + (-38:ℝ)*m3 + (3644:ℝ)*m4 + (208:ℝ)*m5 + (-307:ℝ)*m6 + (5247:ℝ)*m7 + (-5105:ℝ)*m8 + (936:ℝ)*m9 + (525:ℝ)*m10 + (2508:ℝ)*m11 + (-1998:ℝ)*m12 + (5440:ℝ)*m13 + (-307:ℝ)*m14 + (1398:ℝ)*m15 + (7164:ℝ)*m16 + (757:ℝ)*m17 + (-9496:ℝ)*m18 + (-1301:ℝ)*m19 + (3084:ℝ)*m20 + (-999:ℝ)*m21 + (2185:ℝ)*m22 + (1641:ℝ)*m23 + (-1364:ℝ)*m24 + (-4099:ℝ)*m25 + (1998:ℝ)*m26 + (-1384:ℝ)*m28 + (-999:ℝ)*m29 + (5238:ℝ)*m30 + (-1616:ℝ)*m31 + (2429:ℝ)*m32 + (1384:ℝ)*m33 + (4119:ℝ)*m34 + (510:ℝ)*m35 + (1998:ℝ)*m36 + (4056:ℝ)*m37 + (1620:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (648:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (13:ℝ)*v 5) = 0 := by
    have vanishes : (2268:ℝ)*(((-4:ℝ)*v 0 + (13:ℝ)*v 5)*v 0*v 4) = 0 := by
      linear_combination (-6804:ℝ)*m0 + (-3899:ℝ)*m1 + (-3677:ℝ)*m2 + (-355:ℝ)*m3 + (8512:ℝ)*m4 + (6617:ℝ)*m5 + (-2360:ℝ)*m6 + (-8352:ℝ)*m7 + (6224:ℝ)*m8 + (-1638:ℝ)*m9 + (-7482:ℝ)*m10 + (-3948:ℝ)*m11 + (3078:ℝ)*m12 + (-6706:ℝ)*m13 + (-2360:ℝ)*m14 + (-2550:ℝ)*m15 + (-9702:ℝ)*m16 + (13898:ℝ)*m17 + (5614:ℝ)*m18 + (3410:ℝ)*m19 + (12702:ℝ)*m20 + (1539:ℝ)*m21 + (18833:ℝ)*m22 + (-4575:ℝ)*m23 + (7172:ℝ)*m24 + (12925:ℝ)*m25 + (-3078:ℝ)*m26 + (7798:ℝ)*m28 + (1539:ℝ)*m29 + (-7614:ℝ)*m30 + (11690:ℝ)*m31 + (3193:ℝ)*m32 + (-7798:ℝ)*m33 + (-13551:ℝ)*m34 + (-870:ℝ)*m35 + (-3078:ℝ)*m36 + (1092:ℝ)*m37 + (-2268:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2268:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz4)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram169
#print axioms Erdos132.NineIntegralGram169.spectrum
