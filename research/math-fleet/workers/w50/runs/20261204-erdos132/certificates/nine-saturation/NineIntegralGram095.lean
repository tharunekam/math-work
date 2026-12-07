import NineGramPencil

namespace Erdos132.NineIntegralGram095
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 95. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4536d20530c313a650e390b440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 0-v 5) (v 1+v 1-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 4-v 4) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 0-v 5) (v 1+v 4-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 4-v 1) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 0-v 5) (v 1+v 4-v 0)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 0) (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 0+v 0-v 3) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 0)=0 at m10
  simp only [cofactor,zero] at m10
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 0+v 0-v 3) (v 0+v 2-v 3) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 1-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 1) (v 0+v 0-v 3) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 2-v 1) (v 1+v 4-v 0)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 1-v 5) (v 0+v 0-v 3) (v 0+v 3-v 2) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 1-v 1)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 4) (v 0+v 0-v 3) (v 0+v 3-v 2) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 4-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 4-v 1) (v 0+v 0-v 3) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 3-v 4) (v 1+v 4-v 0)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 4-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 1) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 4-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 4-v 1) (v 0+v 0-v 3) (v 0+v 4-v 1) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 4-v 5) (v 1+v 4-v 0)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 1)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 3-v 0) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 1) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 0)=0 at m25
  simp only [cofactor,zero] at m25
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 0-v 3) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 1) (v 1+v 0-v 5) (v 1+v 2-v 1) (v 1+v 4-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 0-v 3) (v 0+v 3-v 0) (v 0+v 1-v 5) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 1-v 1)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 0-v 3) (v 0+v 3-v 0) (v 0+v 4-v 4) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 1) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 4-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 0-v 3) (v 0+v 3-v 0) (v 0+v 4-v 1) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 4-v 0)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 0-v 3) (v 0+v 4-v 4) (v 0+v 4-v 1) (v 0+v 0-v 8) (v 0+v 4-v 1) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 4-v 5) (v 1+v 4-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m33 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 1-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 4-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 4-v 1) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 4-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 0) (v 0+v 1-v 5) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 1-v 1)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 0) (v 0+v 4-v 4) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 0) (v 0+v 4-v 1) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 0+v 1-v 5) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 5)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 6 8
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 5) (v 0+v 4-v 1) (v 0+v 1-v 5) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 0)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 3 3 7 8
  change cofactor (v 0+v 1-v 4) (v 0+v 4-v 4) (v 0+v 4-v 1) (v 0+v 1-v 5) (v 0+v 4-v 1) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 4-v 0)=0 at m41
  simp only [cofactor,zero] at m41
  have m46 := minor real 1 3 6 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 6 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 4-v 0)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 6 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 4-v 5)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-4:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (744:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (1689:ℝ)*m0 + (-2435:ℝ)*m3 + (-47:ℝ)*m4 + (184:ℝ)*m5 + (64:ℝ)*m6 + (-1038:ℝ)*m7 + (1121:ℝ)*m8 + (811:ℝ)*m9 + (251:ℝ)*m10 + (-923:ℝ)*m12 + (225:ℝ)*m14 + (-1151:ℝ)*m15 + (-211:ℝ)*m16 + (275:ℝ)*m17 + (-2758:ℝ)*m18 + (-1095:ℝ)*m19 + (-625:ℝ)*m20 + (973:ℝ)*m21 + (937:ℝ)*m22 + (-2232:ℝ)*m23 + (-822:ℝ)*m24 + (-2105:ℝ)*m25 + (225:ℝ)*m27 + (901:ℝ)*m28 + (275:ℝ)*m29 + (-211:ℝ)*m30 + (590:ℝ)*m31 + (226:ℝ)*m33 + (154:ℝ)*m34 + (-166:ℝ)*m35 + (250:ℝ)*m36 + (38:ℝ)*m37 + (-107:ℝ)*m38 + (2232:ℝ)*m39 + (-372:ℝ)*m40 + (-744:ℝ)*m46 + (1116:ℝ)*m47 + (1116:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (744:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (744:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (1041:ℝ)*m0 + (829:ℝ)*m3 + (-12413:ℝ)*m4 + (9589:ℝ)*m5 + (-320:ℝ)*m6 + (-3087:ℝ)*m7 + (-1234:ℝ)*m8 + (7384:ℝ)*m9 + (-8788:ℝ)*m10 + (-3011:ℝ)*m12 + (2781:ℝ)*m14 + (-1499:ℝ)*m15 + (-5641:ℝ)*m16 + (5321:ℝ)*m17 + (-5182:ℝ)*m18 + (-10056:ℝ)*m19 + (-12406:ℝ)*m20 + (5551:ℝ)*m21 + (5731:ℝ)*m22 + (-1116:ℝ)*m23 + (-18954:ℝ)*m24 + (574:ℝ)*m25 + (2781:ℝ)*m27 + (5911:ℝ)*m28 + (5321:ℝ)*m29 + (-5641:ℝ)*m30 + (13046:ℝ)*m31 + (-2060:ℝ)*m33 + (-1700:ℝ)*m34 + (-100:ℝ)*m35 + (-4040:ℝ)*m36 + (1112:ℝ)*m37 + (-488:ℝ)*m38 + (1116:ℝ)*m39 + (558:ℝ)*m40 + (558:ℝ)*m41 + (-1116:ℝ)*m46 + (1116:ℝ)*m47 + (1116:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (744:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (744:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (1025:ℝ)*m0 + (533:ℝ)*m3 + (-11933:ℝ)*m4 + (9463:ℝ)*m5 + (-380:ℝ)*m6 + (-3257:ℝ)*m7 + (-1384:ℝ)*m8 + (6862:ℝ)*m9 + (-8506:ℝ)*m10 + (-2911:ℝ)*m12 + (2541:ℝ)*m14 + (-1627:ℝ)*m15 + (-5449:ℝ)*m16 + (5069:ℝ)*m17 + (-5398:ℝ)*m18 + (-9942:ℝ)*m19 + (-12256:ℝ)*m20 + (5439:ℝ)*m21 + (5583:ℝ)*m22 + (-1116:ℝ)*m23 + (-18474:ℝ)*m24 + (484:ℝ)*m25 + (2541:ℝ)*m27 + (5727:ℝ)*m28 + (5069:ℝ)*m29 + (-5449:ℝ)*m30 + (12830:ℝ)*m31 + (-2144:ℝ)*m33 + (-1856:ℝ)*m34 + (44:ℝ)*m35 + (-4100:ℝ)*m36 + (716:ℝ)*m37 + (-254:ℝ)*m38 + (1116:ℝ)*m39 + (558:ℝ)*m40 + (558:ℝ)*m41 + (-1116:ℝ)*m46 + (1116:ℝ)*m47 + (1116:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (744:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-7:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (744:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (2562:ℝ)*m0 + (370:ℝ)*m3 + (-24470:ℝ)*m4 + (19393:ℝ)*m5 + (-824:ℝ)*m6 + (-6747:ℝ)*m7 + (-1843:ℝ)*m8 + (15517:ℝ)*m9 + (-18007:ℝ)*m10 + (-6170:ℝ)*m12 + (5508:ℝ)*m14 + (-3374:ℝ)*m15 + (-11338:ℝ)*m16 + (10514:ℝ)*m17 + (-11944:ℝ)*m18 + (-19161:ℝ)*m19 + (-25189:ℝ)*m20 + (11176:ℝ)*m21 + (11500:ℝ)*m22 + (-3348:ℝ)*m23 + (-38172:ℝ)*m24 + (1399:ℝ)*m25 + (5508:ℝ)*m27 + (11824:ℝ)*m28 + (10514:ℝ)*m29 + (-11338:ℝ)*m30 + (26372:ℝ)*m31 + (-4514:ℝ)*m33 + (-3866:ℝ)*m34 + (254:ℝ)*m35 + (-8450:ℝ)*m36 + (1394:ℝ)*m37 + (-401:ℝ)*m38 + (3348:ℝ)*m39 + (186:ℝ)*m40 + (558:ℝ)*m41 + (-1860:ℝ)*m46 + (2232:ℝ)*m47 + (2232:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (744:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (744:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (852:ℝ)*m0 + (-1412:ℝ)*m3 + (-326:ℝ)*m4 + (463:ℝ)*m5 + (64:ℝ)*m6 + (-387:ℝ)*m7 + (563:ℝ)*m8 + (1183:ℝ)*m9 + (-493:ℝ)*m10 + (-272:ℝ)*m12 + (504:ℝ)*m14 + (-500:ℝ)*m15 + (-490:ℝ)*m16 + (554:ℝ)*m17 + (-1828:ℝ)*m18 + (393:ℝ)*m19 + (-1183:ℝ)*m20 + (322:ℝ)*m21 + (286:ℝ)*m22 + (-1116:ℝ)*m23 + (-264:ℝ)*m24 + (-431:ℝ)*m25 + (504:ℝ)*m27 + (250:ℝ)*m28 + (554:ℝ)*m29 + (-490:ℝ)*m30 + (1148:ℝ)*m31 + (226:ℝ)*m33 + (154:ℝ)*m34 + (-166:ℝ)*m35 + (250:ℝ)*m36 + (38:ℝ)*m37 + (-107:ℝ)*m38 + (1116:ℝ)*m39 + (-930:ℝ)*m40 + (-558:ℝ)*m41 + (372:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (744:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram095
#print axioms Erdos132.NineIntegralGram095.spectrum
