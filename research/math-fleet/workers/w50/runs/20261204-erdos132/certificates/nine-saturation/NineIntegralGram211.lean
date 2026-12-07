import NineGramPencil

namespace Erdos132.NineIntegralGram211
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 211. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9250c57036c30c32922406c2448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-12:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-13:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 0) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 2-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 0-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 1) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 2-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 2) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 0-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 3-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 0) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 2-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 0-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m14 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m33 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 0-v 8)=0 at m33
  simp only [cofactor,zero] at m33
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (10:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-5:ℝ)*m0 + (5:ℝ)*m1 + (10:ℝ)*m3 + (3:ℝ)*m4 + (-8:ℝ)*m5 + (-6:ℝ)*m6 + (5:ℝ)*m7 + (-4:ℝ)*m8 + (10:ℝ)*m9 + (-5:ℝ)*m33
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (10:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-10:ℝ)*m0 + (9:ℝ)*m1 + (1:ℝ)*m2 + (12:ℝ)*m3 + (3:ℝ)*m4 + (-8:ℝ)*m5 + (-6:ℝ)*m6 + (8:ℝ)*m7 + (-4:ℝ)*m8 + (10:ℝ)*m9 + (-5:ℝ)*m33
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (10:ℝ)*(((-7:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-15:ℝ)*m0 + (11:ℝ)*m1 + (-1:ℝ)*m2 + (18:ℝ)*m3 + (6:ℝ)*m4 + (-16:ℝ)*m5 + (-12:ℝ)*m6 + (12:ℝ)*m7 + (-8:ℝ)*m8 + (20:ℝ)*m9 + (-10:ℝ)*m33
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-12:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (20:ℝ)*(((-12:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-60:ℝ)*m0 + (43:ℝ)*m1 + (-8:ℝ)*m2 + (104:ℝ)*m3 + (22:ℝ)*m4 + (-62:ℝ)*m5 + (-54:ℝ)*m6 + (51:ℝ)*m7 + (-36:ℝ)*m8 + (90:ℝ)*m9 + (-10:ℝ)*m14 + (10:ℝ)*m16 + (-40:ℝ)*m33
    by_contra bad
    exact (mul_ne_zero (by norm_num : (20:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-13:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (10:ℝ)*(((-13:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (-30:ℝ)*m0 + (25:ℝ)*m1 + (5:ℝ)*m2 + (30:ℝ)*m3 + (13:ℝ)*m4 + (-28:ℝ)*m5 + (-26:ℝ)*m6 + (25:ℝ)*m7 + (-14:ℝ)*m8 + (35:ℝ)*m9 + (-5:ℝ)*m15 + (5:ℝ)*m17 + (-20:ℝ)*m33
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram211
#print axioms Erdos132.NineIntegralGram211.spectrum
