import NineGramPencil

namespace Erdos132.NineIntegralGram198
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 198. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4355d5180d868a26204b458448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-13:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 6) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 0-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 3-v 0)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 1-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 2-v 2) (v 1+v 0-v 1) (v 1+v 0-v 1) (v 1+v 2-v 3) (v 1+v 0-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 2-v 2) (v 1+v 1-v 3) (v 1+v 0-v 1) (v 1+v 2-v 3) (v 1+v 1-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m15 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 0-v 1) (v 1+v 0-v 3) (v 1+v 1-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 1-v 3) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 1-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 1+v 2-v 0) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 2-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 1) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 0-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m21 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 1) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 1-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m23 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 1-v 0)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 2-v 1) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 1+v 2-v 2) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 0)=0 at m24
  unfold cofactor at m24
  have m28 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 4) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 1-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m34 := minor real 1 2 4 2 5 7
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 2+v 1-v 2) (v 2+v 0-v 4) (v 2+v 1-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 3 5 7
  change cofactor (v 0+v 1-v 1) (v 0+v 0-v 0) (v 0+v 1-v 4) (v 1+v 1-v 1) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 2+v 1-v 3) (v 2+v 0-v 4) (v 2+v 1-v 5)=0 at m35
  unfold cofactor at m35
  have c1 : ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (4:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (-1:ℝ)*m0 + (-3:ℝ)*m1 + (4:ℝ)*m2 + (3:ℝ)*m3 + (2:ℝ)*m5 + (1:ℝ)*m6 + (-6:ℝ)*m7 + (-2:ℝ)*m8 + (-1:ℝ)*m10 + (1:ℝ)*m11 + (2:ℝ)*m19
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (4:ℝ)*(((-7:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (-7:ℝ)*m0 + (11:ℝ)*m1 + (-4:ℝ)*m2 + (5:ℝ)*m3 + (-2:ℝ)*m5 + (-9:ℝ)*m6 + (6:ℝ)*m7 + (2:ℝ)*m8 + (9:ℝ)*m10 + (-9:ℝ)*m11 + (14:ℝ)*m19
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (4:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (13:ℝ)*m0 + (15:ℝ)*m1 + (-20:ℝ)*m2 + (-15:ℝ)*m3 + (-10:ℝ)*m5 + (-5:ℝ)*m6 + (14:ℝ)*m7 + (10:ℝ)*m8 + (5:ℝ)*m10 + (-5:ℝ)*m11 + (6:ℝ)*m19
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (4:ℝ)*(((-9:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (27:ℝ)*m0 + (1:ℝ)*m1 + (-44:ℝ)*m2 + (-33:ℝ)*m3 + (10:ℝ)*m5 + (-11:ℝ)*m6 + (50:ℝ)*m7 + (38:ℝ)*m8 + (-16:ℝ)*m9 + (11:ℝ)*m10 + (-11:ℝ)*m11 + (-16:ℝ)*m13 + (16:ℝ)*m15 + (16:ℝ)*m16 + (-16:ℝ)*m17 + (10:ℝ)*m19
    by_contra bad
    exact (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-13:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (12:ℝ)*(((-13:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (-97:ℝ)*m0 + (185:ℝ)*m1 + (68:ℝ)*m2 + (51:ℝ)*m3 + (80:ℝ)*m4 + (-190:ℝ)*m5 + (5:ℝ)*m6 + (-38:ℝ)*m7 + (-138:ℝ)*m8 + (32:ℝ)*m9 + (23:ℝ)*m10 + (-55:ℝ)*m11 + (96:ℝ)*m13 + (-48:ℝ)*m15 + (-72:ℝ)*m16 + (72:ℝ)*m17 + (-12:ℝ)*m18 + (-22:ℝ)*m19 + (4:ℝ)*m21 + (-12:ℝ)*m23 + (48:ℝ)*m24 + (-24:ℝ)*m28 + (24:ℝ)*m34 + (-48:ℝ)*m35
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram198
#print axioms Erdos132.NineIntegralGram198.spectrum
