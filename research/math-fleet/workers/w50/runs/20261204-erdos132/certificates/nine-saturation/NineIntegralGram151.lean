import NineGramPencil

namespace Erdos132.NineIntegralGram151
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 151. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb5954d50b6485030884c340b408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-13:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 0-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 2-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 3-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 1-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 0-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 2-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 1)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 1-v 4) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 0-v 1) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 0-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 0-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 3-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 1-v 4) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 1-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 0-v 2) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 0-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 2-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 1+v 0-v 3) (v 1+v 1-v 4) (v 1+v 0-v 2) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 1+v 0-v 3) (v 1+v 1-v 4) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 2-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 0+v 1-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m19 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 3-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 3) (v 0+v 2-v 3) (v 0+v 1-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 1-v 4) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 0+v 1-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 3) (v 0+v 3-v 2) (v 0+v 1-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 1-v 4) (v 0+v 1-v 0) (v 0+v 3-v 1) (v 0+v 1-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m23 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 3) (v 0+v 1-v 0) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 1+v 2-v 0) (v 0+v 1-v 0) (v 0+v 1-v 3) (v 0+v 2-v 1)=0 at m23
  simp only [cofactor,zero] at m23
  have m26 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 2-v 3) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 1+v 2-v 3) (v 1+v 1-v 4) (v 1+v 0-v 2) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 0+v 0-v 3)=0 at m26
  unfold cofactor at m26
  have m29 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 1+v 0-v 3) (v 1+v 2-v 3) (v 1+v 0-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m31 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 2+v 0-v 3) (v 2+v 3-v 4) (v 2+v 0-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m43 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 0-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 0-v 3) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 0-v 5)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 3 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 0-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 0-v 5)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 3 8 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 2+v 0-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (6:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (6:ℝ)*m1 + (12:ℝ)*m2 + (4:ℝ)*m3 + (-4:ℝ)*m4 + (-18:ℝ)*m5 + (-12:ℝ)*m6 + (-18:ℝ)*m7 + (-6:ℝ)*m8 + (18:ℝ)*m9 + (18:ℝ)*m10 + (-6:ℝ)*m11 + (12:ℝ)*m12 + (-6:ℝ)*m13 + (6:ℝ)*m14 + (-8:ℝ)*m15 + (6:ℝ)*m16 + (-3:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (6:ℝ)*(((-7:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (3:ℝ)*m0 + (16:ℝ)*m1 + (34:ℝ)*m2 + (12:ℝ)*m3 + (-12:ℝ)*m4 + (-50:ℝ)*m5 + (-26:ℝ)*m6 + (-48:ℝ)*m7 + (-18:ℝ)*m8 + (56:ℝ)*m9 + (48:ℝ)*m10 + (-16:ℝ)*m11 + (36:ℝ)*m12 + (-18:ℝ)*m13 + (16:ℝ)*m14 + (-24:ℝ)*m15 + (18:ℝ)*m16 + (-9:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (6:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (3:ℝ)*m0 + (12:ℝ)*m1 + (24:ℝ)*m2 + (8:ℝ)*m3 + (-8:ℝ)*m4 + (-36:ℝ)*m5 + (-18:ℝ)*m6 + (-30:ℝ)*m7 + (-12:ℝ)*m8 + (36:ℝ)*m9 + (30:ℝ)*m10 + (-12:ℝ)*m11 + (24:ℝ)*m12 + (-12:ℝ)*m13 + (12:ℝ)*m14 + (-16:ℝ)*m15 + (12:ℝ)*m16 + (-6:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (6:ℝ)*(((-9:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-3:ℝ)*m0 + (30:ℝ)*m1 + (48:ℝ)*m2 + (16:ℝ)*m3 + (-10:ℝ)*m4 + (-72:ℝ)*m5 + (-42:ℝ)*m6 + (-48:ℝ)*m7 + (-18:ℝ)*m8 + (60:ℝ)*m9 + (48:ℝ)*m10 + (-30:ℝ)*m11 + (36:ℝ)*m12 + (-24:ℝ)*m13 + (30:ℝ)*m14 + (-26:ℝ)*m15 + (18:ℝ)*m16 + (-12:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-13:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (6:ℝ)*(((-13:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (5:ℝ)*m0 + (25:ℝ)*m1 + (47:ℝ)*m2 + (21:ℝ)*m3 + (-19:ℝ)*m4 + (-71:ℝ)*m5 + (-46:ℝ)*m6 + (-81:ℝ)*m7 + (-30:ℝ)*m8 + (92:ℝ)*m9 + (78:ℝ)*m10 + (-23:ℝ)*m11 + (61:ℝ)*m12 + (-35:ℝ)*m13 + (26:ℝ)*m14 + (-41:ℝ)*m15 + (32:ℝ)*m16 + (-7:ℝ)*m17 + (-2:ℝ)*m19 + (-1:ℝ)*m20 + (-1:ℝ)*m21 + (-2:ℝ)*m23 + (1:ℝ)*m26 + (-1:ℝ)*m29 + (-1:ℝ)*m31 + (-2:ℝ)*m43 + (2:ℝ)*m44 + (-18:ℝ)*m45
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram151
#print axioms Erdos132.NineIntegralGram151.spectrum
