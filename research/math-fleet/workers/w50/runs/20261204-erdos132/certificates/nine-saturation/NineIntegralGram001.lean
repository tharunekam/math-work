import NineGramPencil

namespace Erdos132.NineIntegralGram001
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 1. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x964b1c8e37137237236da249000 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-2:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-2:ℝ)*v 1 + (1:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 1 + (1:ℝ)*v 5) = 0 ∧
    ((1:ℝ)*v 0^2 + (-4:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 1) (j := 2) (by decide))
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 0-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 0-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 1-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 1-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 2) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 0-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 1-v 4) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 1-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 1-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 1-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 1-v 4) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m13 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 0+v 0-v 2) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m23 := minor real 1 3 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8)=0 at m23
  simp only [cofactor,zero] at m23
  have m25 := minor real 1 3 5 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 0-v 3) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 3 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 3) (v 0+v 0-v 3) (v 0+v 0-v 2) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 3 5 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 3) (v 0+v 1-v 4) (v 0+v 0-v 3) (v 0+v 0-v 2) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have c2 : ((-4:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (1:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 2)*v 2*v 2) = 0 := by
      linear_combination (-1:ℝ)*m0 + (1:ℝ)*m1
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz2) nz2)) vanishes
  have c3 : ((-2:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (1:ℝ)*(((-2:ℝ)*v 0 + (1:ℝ)*v 3)*v 2*v 2) = 0 := by
      linear_combination (1:ℝ)*m4
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz2) nz2)) vanishes
  have c4 : ((-2:ℝ)*v 1 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (1:ℝ)*(((-2:ℝ)*v 1 + (1:ℝ)*v 4)*v 2*v 2) = 0 := by
      linear_combination (1:ℝ)*m2 + (1:ℝ)*m3 + (-1:ℝ)*m4 + (2:ℝ)*m5 + (2:ℝ)*m7
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz2) nz2)) vanishes
  have c5 : ((-4:ℝ)*v 1 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (1:ℝ)*(((-4:ℝ)*v 1 + (1:ℝ)*v 5)*v 2*v 2) = 0 := by
      linear_combination (1:ℝ)*m8 + (-1:ℝ)*m9 + (-1:ℝ)*m10 + (1:ℝ)*m13 + (1:ℝ)*m15 + (-2:ℝ)*m23 + (-2:ℝ)*m25 + (2:ℝ)*m26 + (2:ℝ)*m27
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz2) nz2)) vanishes
  have c1 : ((1:ℝ)*v 0^2 + (-4:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
    have vanishes : (16:ℝ)*(((1:ℝ)*v 0^2 + (-4:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2)*v 0) = 0 := by
      linear_combination (-2:ℝ)*m0 + (4:ℝ)*m2 + (4:ℝ)*m5 + (-4:ℝ)*m6 + (3:ℝ)*m8 + (-1:ℝ)*m10 + (1:ℝ)*m11 + (3:ℝ)*m13 + (-4:ℝ)*m14 + (-2:ℝ)*m23 + (2:ℝ)*m26 + ((-4:ℝ)*v 0*v 0)*c2 + ((16:ℝ)*v 0*v 1)*c2 + ((-4:ℝ)*v 1*v 1)*c2 + ((2:ℝ)*v 1*v 2)*c2
    by_contra bad
    exact (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram001
#print axioms Erdos132.NineIntegralGram001.spectrum
