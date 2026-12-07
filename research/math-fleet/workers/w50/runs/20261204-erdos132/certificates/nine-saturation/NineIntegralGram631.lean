import NineGramPencil

namespace Erdos132.NineIntegralGram631
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 631. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb52a2d028b10b2a612b2012c688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((-9:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-7:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 4-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 5-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 5-v 4) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 5-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 4-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 0-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 5-v 2) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 5-v 4) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 5-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 0-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 4-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 2) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 5-v 4) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 5-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 4-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 0-v 0) (v 2+v 0-v 4) (v 2+v 3-v 2) (v 2+v 0-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 5-v 2) (v 1+v 0-v 0) (v 1+v 4-v 5) (v 1+v 5-v 4) (v 2+v 0-v 4) (v 2+v 4-v 4) (v 2+v 5-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 4-v 5) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 4-v 4) (v 2+v 4-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 5) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 4-v 5) (v 1+v 0-v 0) (v 2+v 0-v 4) (v 2+v 4-v 4) (v 2+v 0-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 2) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 5-v 4) (v 1+v 4-v 5) (v 2+v 0-v 4) (v 2+v 5-v 5) (v 2+v 4-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 5-v 2) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 5-v 4) (v 1+v 0-v 0) (v 2+v 0-v 4) (v 2+v 5-v 5) (v 2+v 0-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 4-v 5) (v 1+v 0-v 0) (v 2+v 0-v 4) (v 2+v 4-v 0) (v 2+v 0-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 5-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 5-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 0) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 0) (v 0+v 4-v 5) (v 0+v 5-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 5-v 4) (v 2+v 1-v 3) (v 2+v 4-v 4) (v 2+v 5-v 5)=0 at m26
  simp only [cofactor,zero] at m26
  have m28 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 0) (v 0+v 4-v 5) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 0-v 0) (v 2+v 1-v 3) (v 2+v 4-v 4) (v 2+v 0-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m35 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 5) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 4+v 0-v 5) (v 4+v 1-v 5) (v 4+v 4-v 8)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 5-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 5-v 4) (v 4+v 0-v 5) (v 4+v 1-v 5) (v 4+v 5-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 5 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 0) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 4+v 0-v 5) (v 4+v 1-v 5) (v 4+v 0-v 2)=0 at m37
  simp only [cofactor,zero] at m37
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (102:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-22:ℝ)*m0 + (-316:ℝ)*m2 + (-74:ℝ)*m3 + (76:ℝ)*m4 + (322:ℝ)*m5 + (8:ℝ)*m6 + (79:ℝ)*m7 + (63:ℝ)*m8 + (-67:ℝ)*m9 + (-127:ℝ)*m10 + (56:ℝ)*m11 + (-16:ℝ)*m12 + (-4:ℝ)*m13 + (-56:ℝ)*m14 + (40:ℝ)*m15 + (57:ℝ)*m16 + (-642:ℝ)*m17 + (57:ℝ)*m18 + (-346:ℝ)*m19 + (245:ℝ)*m20 + (-10:ℝ)*m22 + (-10:ℝ)*m23 + (2:ℝ)*m24 + (54:ℝ)*m25 + (10:ℝ)*m26 + (296:ℝ)*m28 + (-51:ℝ)*m35
    by_contra bad
    exact (mul_ne_zero (by norm_num : (102:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (204:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (103:ℝ)*m0 + (-2123:ℝ)*m2 + (212:ℝ)*m3 + (284:ℝ)*m4 + (1622:ℝ)*m5 + (-209:ℝ)*m6 + (1589:ℝ)*m7 + (120:ℝ)*m8 + (-959:ℝ)*m9 + (-131:ℝ)*m10 + (271:ℝ)*m11 + (265:ℝ)*m12 + (-686:ℝ)*m13 + (-67:ℝ)*m14 + (689:ℝ)*m15 + (519:ℝ)*m16 + (-5298:ℝ)*m17 + (519:ℝ)*m18 + (-3545:ℝ)*m19 + (2263:ℝ)*m20 + (-287:ℝ)*m22 + (-287:ℝ)*m23 + (496:ℝ)*m24 + (81:ℝ)*m25 + (287:ℝ)*m26 + (1753:ℝ)*m28 + (204:ℝ)*m35 + (-306:ℝ)*m36 + (-306:ℝ)*m37
    by_contra bad
    exact (mul_ne_zero (by norm_num : (204:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-9:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (4:ℝ)*(((-9:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-5:ℝ)*m0 + (1:ℝ)*m2 + (4:ℝ)*m3 + (-4:ℝ)*m4 + (14:ℝ)*m5 + (3:ℝ)*m6 + (9:ℝ)*m7 + (16:ℝ)*m8 + (-11:ℝ)*m9 + (-31:ℝ)*m10 + (3:ℝ)*m11 + (-11:ℝ)*m12 + (10:ℝ)*m13 + (-7:ℝ)*m14 + (-3:ℝ)*m15 + (3:ℝ)*m16 + (6:ℝ)*m17 + (3:ℝ)*m18 + (11:ℝ)*m19 + (-13:ℝ)*m20 + (-3:ℝ)*m22 + (-3:ℝ)*m23 + (13:ℝ)*m25 + (3:ℝ)*m26 + (5:ℝ)*m28 + (-12:ℝ)*m35 + (6:ℝ)*m36 + (6:ℝ)*m37
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-7:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (68:ℝ)*(((-7:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-31:ℝ)*m0 + (-453:ℝ)*m2 + (92:ℝ)*m3 + (36:ℝ)*m4 + (378:ℝ)*m5 + (-15:ℝ)*m6 + (483:ℝ)*m7 + (224:ℝ)*m8 + (-361:ℝ)*m9 + (-325:ℝ)*m10 + (65:ℝ)*m11 + (-89:ℝ)*m12 + (-18:ℝ)*m13 + (3:ℝ)*m14 + (95:ℝ)*m15 + (129:ℝ)*m16 + (-798:ℝ)*m17 + (129:ℝ)*m18 + (-503:ℝ)*m19 + (193:ℝ)*m20 + (-113:ℝ)*m22 + (-113:ℝ)*m23 + (128:ℝ)*m24 + (175:ℝ)*m25 + (113:ℝ)*m26 + (295:ℝ)*m28 + (-68:ℝ)*m35 + (34:ℝ)*m36 + (34:ℝ)*m37
    by_contra bad
    exact (mul_ne_zero (by norm_num : (68:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (68:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (39:ℝ)*m0 + (-211:ℝ)*m2 + (-28:ℝ)*m3 + (60:ℝ)*m4 + (86:ℝ)*m5 + (-25:ℝ)*m6 + (-11:ℝ)*m7 + (-80:ℝ)*m8 + (33:ℝ)*m9 + (93:ℝ)*m10 + (-73:ℝ)*m11 + (33:ℝ)*m12 + (-30:ℝ)*m13 + (5:ℝ)*m14 + (-23:ℝ)*m15 + (-57:ℝ)*m16 + (-514:ℝ)*m17 + (-57:ℝ)*m18 + (-385:ℝ)*m19 + (231:ℝ)*m20 + (-7:ℝ)*m22 + (-7:ℝ)*m23 + (32:ℝ)*m24 + (-71:ℝ)*m25 + (7:ℝ)*m26 + (129:ℝ)*m28 + (68:ℝ)*m35 + (-34:ℝ)*m36 + (-34:ℝ)*m37
    by_contra bad
    exact (mul_ne_zero (by norm_num : (68:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram631
#print axioms Erdos132.NineIntegralGram631.spectrum
