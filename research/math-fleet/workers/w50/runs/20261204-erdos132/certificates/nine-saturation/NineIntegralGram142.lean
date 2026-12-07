import NineGramPencil

namespace Erdos132.NineIntegralGram142
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 142. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92500511a2cb29a65a4c1459408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 6) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 2-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 1-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 1-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 0-v 3) (v 1+v 2-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 2) (v 1+v 1-v 3) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 1-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 2-v 2) (v 0+v 1-v 3) (v 0+v 0-v 8) (v 0+v 2-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m9 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 1-v 3) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 1-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 2) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 3-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 1-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 3) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 2-v 3) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 2-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 2-v 2) (v 1+v 1-v 3) (v 1+v 3-v 2) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 0+v 3-v 1)=0 at m13
  unfold cofactor at m13
  have m14 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 3) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 1-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 1-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 0-v 3) (v 1+v 1-v 3) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 1-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 1-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 2) (v 1+v 0-v 1) (v 1+v 2-v 2) (v 1+v 1-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 2-v 2) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 1-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 1) (v 1+v 1-v 3) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have c1 : ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (12:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (1:ℝ)*m0 + (-5:ℝ)*m1 + (-1:ℝ)*m2 + (6:ℝ)*m3 + (2:ℝ)*m4 + (-1:ℝ)*m5 + (-3:ℝ)*m7 + (-3:ℝ)*m9 + (3:ℝ)*m10 + (6:ℝ)*m11 + (3:ℝ)*m12 + (6:ℝ)*m14
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (12:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (-29:ℝ)*m0 + (1:ℝ)*m1 + (11:ℝ)*m2 + (6:ℝ)*m3 + (-4:ℝ)*m4 + (-25:ℝ)*m5 + (-3:ℝ)*m7 + (-3:ℝ)*m9 + (3:ℝ)*m10 + (6:ℝ)*m11 + (3:ℝ)*m12 + (6:ℝ)*m14
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (12:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (-11:ℝ)*m0 + (1:ℝ)*m1 + (-7:ℝ)*m2 + (6:ℝ)*m3 + (-4:ℝ)*m4 + (-7:ℝ)*m5 + (-3:ℝ)*m7 + (-3:ℝ)*m9 + (3:ℝ)*m10 + (6:ℝ)*m11 + (3:ℝ)*m12 + (6:ℝ)*m14
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-3:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (24:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (1:ℝ)*m0 + (-23:ℝ)*m1 + (-13:ℝ)*m2 + (-30:ℝ)*m3 + (-16:ℝ)*m4 + (23:ℝ)*m5 + (-60:ℝ)*m6 + (-21:ℝ)*m7 + (-15:ℝ)*m9 + (-15:ℝ)*m10 + (-18:ℝ)*m11 + (-33:ℝ)*m12 + (-12:ℝ)*m13 + (18:ℝ)*m14 + (-18:ℝ)*m15 + (6:ℝ)*m17 + (12:ℝ)*m19 + (-12:ℝ)*m22
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (12:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (-18:ℝ)*m0 + (-2:ℝ)*m1 + (10:ℝ)*m2 + (4:ℝ)*m3 + (-4:ℝ)*m4 + (-14:ℝ)*m5 + (-6:ℝ)*m7 + (1:ℝ)*m10 + (4:ℝ)*m11 + (4:ℝ)*m12 + (6:ℝ)*m14 + (3:ℝ)*m15 + (-9:ℝ)*m16 + (-3:ℝ)*m17 + (3:ℝ)*m18 + (6:ℝ)*m20 + (6:ℝ)*m21
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram142
#print axioms Erdos132.NineIntegralGram142.spectrum
