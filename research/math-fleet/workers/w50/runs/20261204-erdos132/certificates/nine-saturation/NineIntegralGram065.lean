import NineGramPencil

namespace Erdos132.NineIntegralGram065
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 65. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xad2749b6d24b2e265c6986c9440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (12:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (12:ℝ)*v 3) = 0 ∧
    ((-13:ℝ)*v 0 + (12:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 2-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m3 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 1) (v 1+v 0-v 3) (v 1+v 0-v 3) (v 1+v 3-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m20 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 2) (v 2+v 0-v 2) (v 2+v 0-v 2) (v 2+v 2-v 8)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 2+v 0-v 2) (v 2+v 0-v 2) (v 2+v 1-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 2+v 0-v 2) (v 2+v 1-v 1) (v 2+v 2-v 8)=0 at m22
  simp only [cofactor,zero] at m22
  have c1 : ((-1:ℝ)*v 0 + (12:ℝ)*v 1) = 0 := by
    have vanishes : (2:ℝ)*(((-1:ℝ)*v 0 + (12:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (-12:ℝ)*m4 + (1:ℝ)*m20 + (6:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((-1:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (2:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (1:ℝ)*m20
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (12:ℝ)*v 3) = 0 := by
    have vanishes : (2:ℝ)*(((-7:ℝ)*v 0 + (12:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (12:ℝ)*m1 + (-12:ℝ)*m4 + (-5:ℝ)*m20 + (6:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-13:ℝ)*v 0 + (12:ℝ)*v 4) = 0 := by
    have vanishes : (2:ℝ)*(((-13:ℝ)*v 0 + (12:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-12:ℝ)*m0 + (60:ℝ)*m1 + (-24:ℝ)*m3 + (-84:ℝ)*m4 + (-35:ℝ)*m20 + (24:ℝ)*m21 + (42:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (6:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-4:ℝ)*m0 + (24:ℝ)*m1 + (-8:ℝ)*m3 + (-36:ℝ)*m4 + (-9:ℝ)*m20 + (18:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram065
#print axioms Erdos132.NineIntegralGram065.spectrum
