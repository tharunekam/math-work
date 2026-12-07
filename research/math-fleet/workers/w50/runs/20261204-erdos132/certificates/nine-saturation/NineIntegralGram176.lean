import NineGramPencil

namespace Erdos132.NineIntegralGram176
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 176. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6c04558c460900b4646122d1048 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-19:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 0-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 1-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 2-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 3-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 1-v 0)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 1-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 2-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 3-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 1) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 1-v 0)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 1+v 1-v 0) (v 1+v 2-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 0) (v 1+v 3-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 0) (v 1+v 1-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m27 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 8)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 3-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 1-v 1) (v 0+v 3-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 1) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 2)=0 at m33
  simp only [cofactor,zero] at m33
  have m36 := minor real 1 2 4 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 1-v 1) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 0+v 1-v 2)=0 at m36
  simp only [cofactor,zero] at m36
  have m45 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 4 5 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 5) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 3-v 2)=0 at m46
  simp only [cofactor,zero] at m46
  have c1 : ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (12:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-6:ℝ)*m1 + (-1:ℝ)*m2 + (1:ℝ)*m4 + (2:ℝ)*m5 + (3:ℝ)*m6 + (-3:ℝ)*m7 + (-3:ℝ)*m9 + (2:ℝ)*m10 + (2:ℝ)*m12 + (3:ℝ)*m13 + (-2:ℝ)*m14 + (2:ℝ)*m15 + (2:ℝ)*m27 + (12:ℝ)*m30 + (-8:ℝ)*m33 + (6:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (12:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (30:ℝ)*m1 + (-31:ℝ)*m2 + (-5:ℝ)*m4 + (26:ℝ)*m5 + (21:ℝ)*m6 + (15:ℝ)*m7 + (15:ℝ)*m9 + (-10:ℝ)*m10 + (26:ℝ)*m12 + (-15:ℝ)*m13 + (10:ℝ)*m14 + (26:ℝ)*m15 + (8:ℝ)*m27 + (12:ℝ)*m30 + (-32:ℝ)*m33 + (-12:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (6:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (24:ℝ)*m1 + (-32:ℝ)*m2 + (-4:ℝ)*m4 + (28:ℝ)*m5 + (24:ℝ)*m6 + (12:ℝ)*m7 + (12:ℝ)*m9 + (-8:ℝ)*m10 + (28:ℝ)*m12 + (-12:ℝ)*m13 + (8:ℝ)*m14 + (28:ℝ)*m15 + (1:ℝ)*m27 + (6:ℝ)*m30 + (-22:ℝ)*m33 + (-6:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (6:ℝ)*(((-13:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (9:ℝ)*m0 + (15:ℝ)*m1 + (-23:ℝ)*m2 + (18:ℝ)*m3 + (-10:ℝ)*m4 + (22:ℝ)*m5 + (51:ℝ)*m6 + (30:ℝ)*m7 + (9:ℝ)*m8 + (15:ℝ)*m9 + (-14:ℝ)*m10 + (3:ℝ)*m11 + (22:ℝ)*m12 + (-12:ℝ)*m13 + (11:ℝ)*m14 + (22:ℝ)*m15 + (1:ℝ)*m27 + (6:ℝ)*m30 + (-6:ℝ)*m31 + (-28:ℝ)*m33 + (-15:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-19:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (24:ℝ)*(((-19:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-48:ℝ)*m1 + (-17:ℝ)*m2 + (5:ℝ)*m4 + (22:ℝ)*m5 + (177:ℝ)*m6 + (3:ℝ)*m7 + (18:ℝ)*m8 + (99:ℝ)*m9 + (-86:ℝ)*m10 + (78:ℝ)*m11 + (22:ℝ)*m12 + (15:ℝ)*m13 + (-28:ℝ)*m14 + (22:ℝ)*m15 + (70:ℝ)*m27 + (-36:ℝ)*m28 + (36:ℝ)*m29 + (96:ℝ)*m30 + (-48:ℝ)*m31 + (36:ℝ)*m32 + (-292:ℝ)*m33 + (-36:ℝ)*m36 + (-168:ℝ)*m45 + (72:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram176
#print axioms Erdos132.NineIntegralGram176.spectrum
