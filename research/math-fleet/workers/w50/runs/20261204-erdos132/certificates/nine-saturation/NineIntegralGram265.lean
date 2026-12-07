import NineGramPencil

namespace Erdos132.NineIntegralGram265
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 265. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x12d8096d14c94d10d140a4d1088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 0-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 1-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 1-v 2) (v 2+v 0-v 1) (v 2+v 0-v 1) (v 2+v 1-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m10 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 0+v 0-v 0) (v 0+v 1-v 1) (v 0+v 0-v 8)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 0+v 0-v 0) (v 0+v 1-v 1) (v 0+v 1-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m14 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 1-v 8)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 3-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 5 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 2) (v 1+v 2-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 5 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 5 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 2-v 1) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 2-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 5 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 3-v 2) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 3-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 5 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 2-v 1) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 2-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have c1 : ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (24:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (-5:ℝ)*m0 + (-12:ℝ)*m1 + (-8:ℝ)*m2 + (8:ℝ)*m10 + (8:ℝ)*m11 + (12:ℝ)*m14
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (24:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (1:ℝ)*m0 + (-12:ℝ)*m1 + (16:ℝ)*m2 + (-16:ℝ)*m10 + (-16:ℝ)*m11 + (12:ℝ)*m14
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (24:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (-8:ℝ)*m0 + (-48:ℝ)*m1 + (7:ℝ)*m2 + (9:ℝ)*m3 + (-36:ℝ)*m5 + (-16:ℝ)*m10 + (-16:ℝ)*m11 + (12:ℝ)*m14
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-4:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (96:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-5:ℝ)*m0 + (-84:ℝ)*m1 + (73:ℝ)*m2 + (15:ℝ)*m3 + (-36:ℝ)*m4 + (-60:ℝ)*m5 + (60:ℝ)*m7 + (-64:ℝ)*m10 + (-64:ℝ)*m11 + (24:ℝ)*m14 + (-12:ℝ)*m15 + (-12:ℝ)*m17 + (-48:ℝ)*m19
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (96:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (-49:ℝ)*m0 + (-84:ℝ)*m1 + (17:ℝ)*m2 + (111:ℝ)*m3 + (36:ℝ)*m4 + (-60:ℝ)*m5 + (-60:ℝ)*m6 + (-60:ℝ)*m7 + (-32:ℝ)*m10 + (-32:ℝ)*m11 + (24:ℝ)*m14 + (-12:ℝ)*m16 + (-12:ℝ)*m18 + (-48:ℝ)*m20
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram265
#print axioms Erdos132.NineIntegralGram265.spectrum
