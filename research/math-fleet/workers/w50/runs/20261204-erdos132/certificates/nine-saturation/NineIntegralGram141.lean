import NineGramPencil

namespace Erdos132.NineIntegralGram141
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 141. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49154d4912da344451443251408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (2:ℝ)*v 1) = 0 ∧
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (-4:ℝ)*v 2 + (2:ℝ)*v 4) = 0 ∧
    ((-2:ℝ)*v 2 + (1:ℝ)*v 5) = 0 ∧
    ((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 2 + (4:ℝ)*v 2^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 0-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 2-v 3)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 1-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 2-v 1)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 1-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 1-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 1)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 1-v 0) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 0+v 1-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 2-v 5) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 0+v 2-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 0+v 1-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 0+v 1-v 2) (v 0+v 0-v 8) (v 0+v 2-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m17 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 1-v 2) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 1-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 2-v 5) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 2-v 1)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 1-v 1) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 0+v 1-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m25 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 1-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 1-v 1)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 1-v 0) (v 2+v 0-v 1) (v 2+v 0-v 3) (v 2+v 1-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 0) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 2) (v 2+v 2-v 2)=0 at m28
  simp only [cofactor,zero] at m28
  have m41 := minor real 1 3 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 2+v 0-v 1) (v 2+v 0-v 3) (v 2+v 1-v 2)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 3 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 0+v 1-v 3) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 1-v 2)=0 at m42
  simp only [cofactor,zero] at m42
  have c1 : ((-1:ℝ)*v 0 + (2:ℝ)*v 1) = 0 := by
    have vanishes : (3:ℝ)*(((-1:ℝ)*v 0 + (2:ℝ)*v 1)*v 0*v 0) = 0 := by
      linear_combination (2:ℝ)*m0 + (-2:ℝ)*m1 + (2:ℝ)*m2 + (-1:ℝ)*m4 + (-2:ℝ)*m5 + (2:ℝ)*m6 + (-1:ℝ)*m7 + (-1:ℝ)*m10 + (3:ℝ)*m12 + (-2:ℝ)*m13 + (1:ℝ)*m27 + (-1:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (3:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 2 + (1:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-2:ℝ)*m0 + (2:ℝ)*m1 + (-2:ℝ)*m2 + (1:ℝ)*m4 + (2:ℝ)*m5 + (-2:ℝ)*m6 + (-1:ℝ)*m7 + (3:ℝ)*m9 + (1:ℝ)*m10 + (-3:ℝ)*m12 + (2:ℝ)*m13 + (-1:ℝ)*m27 + (1:ℝ)*m41 + (1:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (-4:ℝ)*v 2 + (2:ℝ)*v 4) = 0 := by
    have vanishes : (3:ℝ)*(((-1:ℝ)*v 0 + (-4:ℝ)*v 2 + (2:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-3:ℝ)*m0 + (2:ℝ)*m1 + (-2:ℝ)*m2 + (1:ℝ)*m4 + (2:ℝ)*m5 + (-3:ℝ)*m7 + (6:ℝ)*m9 + (1:ℝ)*m10 + (-3:ℝ)*m12 + (2:ℝ)*m13 + (-1:ℝ)*m27 + (2:ℝ)*m41 + (1:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-2:ℝ)*v 2 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (6:ℝ)*(((-2:ℝ)*v 2 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (-1:ℝ)*m0 + (-2:ℝ)*m7 + (2:ℝ)*m8 + (4:ℝ)*m9 + (2:ℝ)*m41
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c2 : ((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 2 + (4:ℝ)*v 2^2) = 0 := by
    have vanishes : (6:ℝ)*(((1:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 2 + (4:ℝ)*v 2^2)*v 0) = 0 := by
      linear_combination (-79:ℝ)*m0 + (-82:ℝ)*m1 + (82:ℝ)*m2 + (10:ℝ)*m3 + (22:ℝ)*m4 + (142:ℝ)*m5 + (88:ℝ)*m6 + (-14:ℝ)*m7 + (-174:ℝ)*m9 + (42:ℝ)*m10 + (-4:ℝ)*m11 + (142:ℝ)*m12 + (-2:ℝ)*m13 + (-6:ℝ)*m17 + (-6:ℝ)*m18 + (12:ℝ)*m19 + (-18:ℝ)*m20 + (6:ℝ)*m25 + (-6:ℝ)*m26 + (-14:ℝ)*m27 + (12:ℝ)*m28 + (16:ℝ)*m41 + (-10:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c1,c3,c4,c5,c2⟩

end Erdos132.NineIntegralGram141
#print axioms Erdos132.NineIntegralGram141.spectrum
