import NineGramPencil

namespace Erdos132.NineIntegralGram437
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 437. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6ab2a92554d54a2a1549311688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-7:ℝ)*v 0 + (16:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (16:ℝ)*v 2) = 0 ∧
    ((-13:ℝ)*v 0 + (16:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (16:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 1) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 3-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 1-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 1) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 2-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 4-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 5) (v 2+v 0-v 1) (v 2+v 1-v 1) (v 2+v 1-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 2-v 1) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 1) (v 1+v 0-v 1) (v 1+v 2-v 1) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 2-v 1) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 1-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 2-v 1) (v 1+v 0-v 1) (v 1+v 3-v 2) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 2-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 3-v 2) (v 1+v 1-v 5) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 1-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m15 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 4-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 5) (v 1+v 1-v 5) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 1-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m19 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 1-v 1) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 1) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 1) (v 1+v 2-v 5) (v 2+v 1-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m31 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 5) (v 3+v 1-v 2) (v 3+v 1-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 1) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 3+v 0-v 5) (v 3+v 1-v 2) (v 3+v 2-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m34 := minor real 1 2 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 1) (v 1+v 1-v 5) (v 3+v 0-v 5) (v 3+v 2-v 1) (v 3+v 1-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m39 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 4) (v 3+v 0-v 5) (v 3+v 2-v 1) (v 3+v 1-v 5)=0 at m39
  simp only [cofactor,zero] at m39
  have c1 : ((-7:ℝ)*v 0 + (16:ℝ)*v 1) = 0 := by
    have vanishes : (1:ℝ)*(((-7:ℝ)*v 0 + (16:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (7:ℝ)*m0 + (1:ℝ)*m1 + (-2:ℝ)*m2 + (-14:ℝ)*m3 + (5:ℝ)*m5 + (-6:ℝ)*m6 + (-6:ℝ)*m7 + (2:ℝ)*m8 + (-1:ℝ)*m10 + (-1:ℝ)*m11 + (-2:ℝ)*m12 + (-2:ℝ)*m13 + (-4:ℝ)*m19 + (-8:ℝ)*m20 + (-2:ℝ)*m31 + (-3:ℝ)*m32 + (3:ℝ)*m34 + (-2:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (16:ℝ)*v 2) = 0 := by
    have vanishes : (1:ℝ)*(((-3:ℝ)*v 0 + (16:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-13:ℝ)*m0 + (5:ℝ)*m1 + (6:ℝ)*m2 + (42:ℝ)*m3 + (-7:ℝ)*m5 + (18:ℝ)*m6 + (18:ℝ)*m7 + (-6:ℝ)*m8 + (-5:ℝ)*m10 + (-5:ℝ)*m11 + (6:ℝ)*m12 + (6:ℝ)*m13 + (12:ℝ)*m19 + (24:ℝ)*m20 + (6:ℝ)*m31 + (1:ℝ)*m32 + (-1:ℝ)*m34 + (6:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-13:ℝ)*v 0 + (16:ℝ)*v 3) = 0 := by
    have vanishes : (1:ℝ)*(((-13:ℝ)*v 0 + (16:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (-11:ℝ)*m0 + (11:ℝ)*m1 + (-6:ℝ)*m2 + (22:ℝ)*m3 + (7:ℝ)*m5 + (-2:ℝ)*m6 + (14:ℝ)*m7 + (-10:ℝ)*m8 + (-11:ℝ)*m10 + (-11:ℝ)*m11 + (10:ℝ)*m12 + (10:ℝ)*m13 + (4:ℝ)*m19 + (8:ℝ)*m20 + (-6:ℝ)*m31 + (-1:ℝ)*m32 + (1:ℝ)*m34 + (10:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (1:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (1:ℝ)*m0 + (3:ℝ)*m1 + (2:ℝ)*m2 + (10:ℝ)*m3 + (-2:ℝ)*m4 + (-3:ℝ)*m5 + (6:ℝ)*m6 + (8:ℝ)*m7 + (2:ℝ)*m8 + (-2:ℝ)*m9 + (-3:ℝ)*m10 + (-3:ℝ)*m11 + (2:ℝ)*m12 + (2:ℝ)*m13 + (-2:ℝ)*m15 + (2:ℝ)*m16 + (2:ℝ)*m31 + (-1:ℝ)*m32 + (1:ℝ)*m34 + (2:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (16:ℝ)*v 5) = 0 := by
    have vanishes : (1:ℝ)*(((-1:ℝ)*v 0 + (16:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (25:ℝ)*m0 + (7:ℝ)*m1 + (2:ℝ)*m2 + (-2:ℝ)*m3 + (3:ℝ)*m5 + (6:ℝ)*m6 + (22:ℝ)*m7 + (30:ℝ)*m8 + (-7:ℝ)*m10 + (-7:ℝ)*m11 + (2:ℝ)*m12 + (2:ℝ)*m13 + (-12:ℝ)*m19 + (-24:ℝ)*m20 + (2:ℝ)*m31 + (-5:ℝ)*m32 + (5:ℝ)*m34 + (2:ℝ)*m39
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram437
#print axioms Erdos132.NineIntegralGram437.spectrum
