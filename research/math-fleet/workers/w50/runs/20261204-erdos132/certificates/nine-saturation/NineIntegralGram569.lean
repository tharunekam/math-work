import NineGramPencil

namespace Erdos132.NineIntegralGram569
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 569. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8e466424b8d32e28644ca854688 f v)
    (distinct : ∀ i < 5, ∀ j < 5, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (9:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 4-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 1-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 4) (v 2+v 0-v 1) (v 2+v 3-v 2) (v 2+v 4-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 3-v 2) (v 2+v 1-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 4-v 3) (v 2+v 2-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 4-v 3) (v 2+v 1-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 4-v 3) (v 2+v 0-v 1) (v 2+v 4-v 3) (v 2+v 4-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 4-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 4-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m19 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 3+v 0-v 3) (v 3+v 1-v 2) (v 3+v 3-v 8)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 3+v 0-v 3) (v 3+v 1-v 2) (v 3+v 4-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 3+v 0-v 3) (v 3+v 1-v 2) (v 3+v 1-v 4)=0 at m21
  simp only [cofactor,zero] at m21
  have m23 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 4) (v 3+v 0-v 3) (v 3+v 3-v 8) (v 3+v 4-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 3+v 0-v 3) (v 3+v 3-v 8) (v 3+v 2-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have c1 : ((-4:ℝ)*v 0 + (9:ℝ)*v 1) = 0 := by
    have vanishes : (6:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-9:ℝ)*m0 + (18:ℝ)*m1 + (38:ℝ)*m2 + (32:ℝ)*m3 + (-20:ℝ)*m4 + (-26:ℝ)*m5 + (-46:ℝ)*m6 + (10:ℝ)*m7 + (17:ℝ)*m8 + (-34:ℝ)*m9 + (-17:ℝ)*m11 + (12:ℝ)*m19 + (-16:ℝ)*m20 + (16:ℝ)*m21 + (48:ℝ)*m23 + (-24:ℝ)*m24
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (9:ℝ)*v 2) = 0 := by
    have vanishes : (6:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-45:ℝ)*m0 + (36:ℝ)*m1 + (116:ℝ)*m2 + (74:ℝ)*m3 + (-80:ℝ)*m4 + (-14:ℝ)*m5 + (-76:ℝ)*m6 + (40:ℝ)*m7 + (41:ℝ)*m8 + (44:ℝ)*m9 + (-90:ℝ)*m10 + (31:ℝ)*m11 + (30:ℝ)*m19 + (-28:ℝ)*m20 + (-8:ℝ)*m21 + (48:ℝ)*m23 + (-24:ℝ)*m24
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (6:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-3:ℝ)*m0 + (6:ℝ)*m1 + (11:ℝ)*m2 + (17:ℝ)*m3 + (-14:ℝ)*m4 + (-8:ℝ)*m5 + (-22:ℝ)*m6 + (10:ℝ)*m7 + (2:ℝ)*m8 + (-7:ℝ)*m9 + (-3:ℝ)*m10 + (-5:ℝ)*m11 + (6:ℝ)*m19 + (-4:ℝ)*m20 + (4:ℝ)*m21 + (24:ℝ)*m23 + (-12:ℝ)*m24
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (6:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (9:ℝ)*m0 + (5:ℝ)*m2 + (-1:ℝ)*m3 + (-5:ℝ)*m4 + (-11:ℝ)*m5 + (-52:ℝ)*m6 + (16:ℝ)*m7 + (20:ℝ)*m8 + (-40:ℝ)*m9 + (-20:ℝ)*m11 + (12:ℝ)*m19 + (-4:ℝ)*m20 + (4:ℝ)*m21 + (48:ℝ)*m23 + (-24:ℝ)*m24
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4⟩

end Erdos132.NineIntegralGram569
#print axioms Erdos132.NineIntegralGram569.spectrum
