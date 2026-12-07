import NineGramPencil

namespace Erdos132.NineIntegralGram611
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 611. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24a962a6da4daa4b2c711b24688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-13:ℝ)*v 0 + (12:ℝ)*v 3) = 0 ∧
    ((-7:ℝ)*v 0 + (12:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (12:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 4-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 2) (v 2+v 1-v 5) (v 2+v 4-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 0-v 2) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 2+v 0-v 2) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 4-v 2) (v 1+v 4-v 5) (v 2+v 0-v 2) (v 2+v 4-v 5) (v 2+v 4-v 5)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m12 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 4) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 4-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 4) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 5-v 5) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 5-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m18 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 1+v 4-v 4) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 4-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 4-v 4) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 1+v 4-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 2) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 1+v 5-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 2+v 5-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m24 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 3) (v 0+v 4-v 4) (v 1+v 3-v 4) (v 1+v 4-v 4) (v 1+v 4-v 2) (v 2+v 3-v 1) (v 2+v 4-v 1) (v 2+v 4-v 5)=0 at m24
  unfold cofactor at m24
  have m25 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 3) (v 0+v 4-v 5) (v 1+v 3-v 4) (v 1+v 4-v 4) (v 1+v 4-v 5) (v 2+v 3-v 1) (v 2+v 4-v 1) (v 2+v 4-v 5)=0 at m25
  unfold cofactor at m25
  have m26 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 4) (v 0+v 4-v 5) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 1+v 4-v 5) (v 2+v 3-v 1) (v 2+v 4-v 5) (v 2+v 4-v 5)=0 at m26
  unfold cofactor at m26
  have m27 := minor real 1 2 3 4 6 8
  change cofactor (v 0+v 3-v 4) (v 0+v 4-v 4) (v 0+v 5-v 4) (v 1+v 3-v 4) (v 1+v 4-v 2) (v 1+v 5-v 5) (v 2+v 3-v 1) (v 2+v 4-v 5) (v 2+v 5-v 5)=0 at m27
  unfold cofactor at m27
  have m28 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 3+v 0-v 4) (v 3+v 1-v 4) (v 3+v 3-v 8)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 3+v 0-v 4) (v 3+v 1-v 4) (v 3+v 4-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 3+v 0-v 4) (v 3+v 1-v 4) (v 3+v 4-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 1-v 4) (v 3+v 4-v 2)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 5-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 5-v 5) (v 3+v 0-v 4) (v 3+v 1-v 4) (v 3+v 5-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 3-v 4) (v 3+v 0-v 4) (v 3+v 2-v 1) (v 3+v 3-v 8)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 4-v 3) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 4-v 4) (v 3+v 0-v 4) (v 3+v 2-v 1) (v 3+v 4-v 1)=0 at m34
  simp only [cofactor,zero] at m34
  have m39 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 2+v 0-v 2) (v 2+v 2-v 8) (v 2+v 3-v 1) (v 3+v 0-v 4) (v 3+v 2-v 1) (v 3+v 3-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have c1 : ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (10:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (13:ℝ)*m0 + (1:ℝ)*m1 + (10:ℝ)*m2 + (-38:ℝ)*m3 + (7:ℝ)*m4 + (18:ℝ)*m5 + (-24:ℝ)*m6 + (2:ℝ)*m7 + (16:ℝ)*m8 + (24:ℝ)*m9 + (-4:ℝ)*m10 + (4:ℝ)*m12 + (-12:ℝ)*m14 + (-12:ℝ)*m15 + (2:ℝ)*m18 + (24:ℝ)*m19 + (-16:ℝ)*m20 + (-16:ℝ)*m21 + (4:ℝ)*m24 + (-8:ℝ)*m25 + (-16:ℝ)*m26 + (-16:ℝ)*m27 + (-1:ℝ)*m28 + (3:ℝ)*m29 + (6:ℝ)*m31 + (2:ℝ)*m32 + (3:ℝ)*m33 + (-3:ℝ)*m34
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (10:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (17:ℝ)*m0 + (14:ℝ)*m1 + (20:ℝ)*m2 + (-52:ℝ)*m3 + (-2:ℝ)*m4 + (22:ℝ)*m5 + (-6:ℝ)*m6 + (18:ℝ)*m7 + (-6:ℝ)*m8 + (56:ℝ)*m9 + (-26:ℝ)*m10 + (6:ℝ)*m12 + (30:ℝ)*m13 + (-48:ℝ)*m14 + (-48:ℝ)*m15 + (8:ℝ)*m18 + (36:ℝ)*m19 + (-14:ℝ)*m20 + (-14:ℝ)*m21 + (6:ℝ)*m24 + (-12:ℝ)*m25 + (-44:ℝ)*m26 + (-44:ℝ)*m27 + (-4:ℝ)*m28 + (2:ℝ)*m29 + (4:ℝ)*m31 + (-2:ℝ)*m32 + (2:ℝ)*m33 + (-2:ℝ)*m34 + (5:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-13:ℝ)*v 0 + (12:ℝ)*v 3) = 0 := by
    have vanishes : (10:ℝ)*(((-13:ℝ)*v 0 + (12:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-187:ℝ)*m0 + (-109:ℝ)*m1 + (-250:ℝ)*m2 + (722:ℝ)*m3 + (67:ℝ)*m4 + (-122:ℝ)*m5 + (-24:ℝ)*m6 + (-138:ℝ)*m7 + (156:ℝ)*m8 + (-616:ℝ)*m9 + (136:ℝ)*m10 + (24:ℝ)*m12 + (-360:ℝ)*m13 + (288:ℝ)*m14 + (288:ℝ)*m15 + (152:ℝ)*m18 + (144:ℝ)*m19 + (-296:ℝ)*m20 + (-296:ℝ)*m21 + (264:ℝ)*m24 + (-528:ℝ)*m25 + (304:ℝ)*m26 + (304:ℝ)*m27 + (29:ℝ)*m28 + (53:ℝ)*m29 + (-120:ℝ)*m30 + (-14:ℝ)*m31 + (-38:ℝ)*m32 + (83:ℝ)*m33 + (-53:ℝ)*m34 + (20:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-7:ℝ)*v 0 + (12:ℝ)*v 4) = 0 := by
    have vanishes : (10:ℝ)*(((-7:ℝ)*v 0 + (12:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (47:ℝ)*m0 + (59:ℝ)*m1 + (50:ℝ)*m2 + (-142:ℝ)*m3 + (13:ℝ)*m4 + (82:ℝ)*m5 + (-36:ℝ)*m6 + (78:ℝ)*m7 + (24:ℝ)*m8 + (176:ℝ)*m9 + (-116:ℝ)*m10 + (36:ℝ)*m12 + (120:ℝ)*m13 + (-228:ℝ)*m14 + (-228:ℝ)*m15 + (38:ℝ)*m18 + (216:ℝ)*m19 + (-104:ℝ)*m20 + (-104:ℝ)*m21 + (36:ℝ)*m24 + (-72:ℝ)*m25 + (-224:ℝ)*m26 + (-224:ℝ)*m27 + (-19:ℝ)*m28 + (17:ℝ)*m29 + (34:ℝ)*m31 + (-2:ℝ)*m32 + (17:ℝ)*m33 + (-17:ℝ)*m34 + (20:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (12:ℝ)*v 5) = 0 := by
    have vanishes : (2:ℝ)*(((-1:ℝ)*v 0 + (12:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (13:ℝ)*m0 + (-5:ℝ)*m1 + (10:ℝ)*m2 + (-26:ℝ)*m3 + (-1:ℝ)*m4 + (2:ℝ)*m5 + (12:ℝ)*m6 + (6:ℝ)*m7 + (-12:ℝ)*m8 + (16:ℝ)*m9 + (-16:ℝ)*m10 + (24:ℝ)*m13 + (-24:ℝ)*m14 + (-24:ℝ)*m15 + (4:ℝ)*m18 + (8:ℝ)*m20 + (8:ℝ)*m21 + (-16:ℝ)*m26 + (-16:ℝ)*m27 + (1:ℝ)*m28 + (1:ℝ)*m29 + (2:ℝ)*m31 + (2:ℝ)*m32 + (-5:ℝ)*m33 + (-1:ℝ)*m34 + (4:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram611
#print axioms Erdos132.NineIntegralGram611.spectrum
