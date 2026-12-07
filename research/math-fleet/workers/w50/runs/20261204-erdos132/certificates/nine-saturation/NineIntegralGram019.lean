import NineGramPencil

namespace Erdos132.NineIntegralGram019
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 19. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa4c5148d06504d169a041691040 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-9:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 0-v 1) (v 1+v 0-v 0) (v 1+v 0-v 3) (v 1+v 0-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 1-v 2) (v 1+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 0-v 3) (v 1+v 2-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m5 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 1-v 2) (v 1+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m11 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 0-v 8)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 2-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 0) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 3-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 1-v 2) (v 0+v 2-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 1-v 3) (v 0+v 2-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 2-v 4) (v 0+v 2-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m22 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 2+v 0-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8)=0 at m22
  simp only [cofactor,zero] at m22
  have m25 := minor real 1 2 7 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 0) (v 2+v 0-v 3) (v 2+v 0-v 2) (v 2+v 3-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m27 := minor real 1 2 7 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 0-v 1) (v 0+v 3-v 0) (v 2+v 0-v 3) (v 2+v 0-v 4) (v 2+v 3-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (2:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (7:ℝ)*m0 + (-2:ℝ)*m1 + (-14:ℝ)*m2 + (-6:ℝ)*m3 + (7:ℝ)*m5 + (6:ℝ)*m6 + (-1:ℝ)*m11 + (-2:ℝ)*m13 + (-1:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (2:ℝ)*(((-7:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (14:ℝ)*m0 + (-6:ℝ)*m1 + (-26:ℝ)*m2 + (-12:ℝ)*m3 + (12:ℝ)*m5 + (10:ℝ)*m6 + (-3:ℝ)*m11 + (-4:ℝ)*m13 + (-2:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (2:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (9:ℝ)*m0 + (-4:ℝ)*m1 + (-16:ℝ)*m2 + (-8:ℝ)*m3 + (7:ℝ)*m5 + (6:ℝ)*m6 + (-2:ℝ)*m11 + (-2:ℝ)*m13 + (-1:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (2:ℝ)*(((-13:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (26:ℝ)*m0 + (-10:ℝ)*m1 + (-50:ℝ)*m2 + (-22:ℝ)*m3 + (24:ℝ)*m5 + (20:ℝ)*m6 + (-5:ℝ)*m11 + (-1:ℝ)*m12 + (-8:ℝ)*m13 + (1:ℝ)*m15 + (-4:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-9:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (4:ℝ)*(((-9:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (41:ℝ)*m0 + (-20:ℝ)*m1 + (-68:ℝ)*m2 + (-40:ℝ)*m3 + (27:ℝ)*m5 + (28:ℝ)*m6 + (-11:ℝ)*m11 + (3:ℝ)*m12 + (-10:ℝ)*m13 + (-4:ℝ)*m14 + (-5:ℝ)*m15 + (2:ℝ)*m16 + (2:ℝ)*m17 + (-5:ℝ)*m22 + (-2:ℝ)*m25 + (2:ℝ)*m27
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram019
#print axioms Erdos132.NineIntegralGram019.spectrum
