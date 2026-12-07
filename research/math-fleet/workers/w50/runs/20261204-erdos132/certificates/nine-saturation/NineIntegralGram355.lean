import NineGramPencil

namespace Erdos132.NineIntegralGram355
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 355. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x849b2991554d48d8e244a8d1488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (12:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (12:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 1-v 5)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 2-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 4-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 2-v 1) (v 2+v 1-v 5)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 2) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 2-v 2) (v 2+v 0-v 1) (v 2+v 2-v 1) (v 2+v 2-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 1) (v 2+v 3-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 2-v 1) (v 2+v 4-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 2) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m12 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 2-v 1)=0 at m12
  simp only [cofactor,zero] at m12
  have m14 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 2-v 1) (v 2+v 1-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 2) (v 2+v 1-v 4) (v 2+v 2-v 1) (v 2+v 2-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 2-v 1) (v 2+v 3-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 2-v 1) (v 2+v 4-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 1-v 5) (v 2+v 3-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m21 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 2-v 1) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 2+v 2-v 1) (v 2+v 1-v 5) (v 2+v 3-v 5)=0 at m21
  unfold cofactor at m21
  have m23 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 2-v 4)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 3-v 1)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 1-v 5) (v 2+v 4-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 2) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 2-v 2) (v 2+v 0-v 1) (v 2+v 2-v 1) (v 2+v 2-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 1) (v 2+v 3-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 4) (v 2+v 3-v 1)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 2) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 4) (v 2+v 3-v 1)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 5) (v 2+v 1-v 5) (v 2+v 2-v 1) (v 2+v 2-v 8)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 2-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 2) (v 2+v 1-v 5) (v 2+v 2-v 1) (v 2+v 2-v 4)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 1-v 5) (v 2+v 2-v 1) (v 2+v 3-v 1)=0 at m35
  simp only [cofactor,zero] at m35
  have m37 := minor real 1 2 4 2 7 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 5) (v 2+v 1-v 5) (v 2+v 3-v 1) (v 2+v 4-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m39 := minor real 1 2 7 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 1-v 2) (v 3+v 4-v 4)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 7 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 2-v 1) (v 3+v 4-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have c1 : ((-1:ℝ)*v 0 + (12:ℝ)*v 1) = 0 := by
    have vanishes : (8:ℝ)*(((-1:ℝ)*v 0 + (12:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (81:ℝ)*m0 + (-89:ℝ)*m1 + (49:ℝ)*m2 + (-50:ℝ)*m3 + (7:ℝ)*m4 + (45:ℝ)*m5 + (-40:ℝ)*m6 + (-40:ℝ)*m7 + (-30:ℝ)*m8 + (-4:ℝ)*m9 + (-36:ℝ)*m10 + (-10:ℝ)*m12 + (-20:ℝ)*m14 + (60:ℝ)*m15 + (-28:ℝ)*m16 + (20:ℝ)*m17 + (-6:ℝ)*m18 + (54:ℝ)*m19 + (-12:ℝ)*m21 + (-54:ℝ)*m23 + (6:ℝ)*m24 + (18:ℝ)*m25 + (2:ℝ)*m26 + (-52:ℝ)*m27 + (46:ℝ)*m28 + (12:ℝ)*m29 + (-6:ℝ)*m30 + (16:ℝ)*m31 + (-12:ℝ)*m32 + (-36:ℝ)*m33 + (36:ℝ)*m34 + (24:ℝ)*m35 + (12:ℝ)*m37 + (12:ℝ)*m39 + (-12:ℝ)*m40
    by_contra bad
    exact (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (12:ℝ)*v 2) = 0 := by
    have vanishes : (8:ℝ)*(((-7:ℝ)*v 0 + (12:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-33:ℝ)*m0 + (25:ℝ)*m1 + (31:ℝ)*m2 + (130:ℝ)*m3 + (-23:ℝ)*m4 + (-45:ℝ)*m5 + (-40:ℝ)*m6 + (-40:ℝ)*m7 + (30:ℝ)*m8 + (20:ℝ)*m9 + (36:ℝ)*m10 + (74:ℝ)*m12 + (52:ℝ)*m14 + (132:ℝ)*m15 + (-4:ℝ)*m16 + (-52:ℝ)*m17 + (6:ℝ)*m18 + (-54:ℝ)*m19 + (12:ℝ)*m21 + (6:ℝ)*m23 + (42:ℝ)*m24 + (-66:ℝ)*m25 + (14:ℝ)*m26 + (20:ℝ)*m27 + (34:ℝ)*m28 + (-12:ℝ)*m29 + (6:ℝ)*m30 + (-32:ℝ)*m31 + (12:ℝ)*m32 + (36:ℝ)*m33 + (-36:ℝ)*m34 + (-24:ℝ)*m35 + (-12:ℝ)*m37 + (-12:ℝ)*m39 + (12:ℝ)*m40
    by_contra bad
    exact (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (8:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-21:ℝ)*m0 + (-19:ℝ)*m1 + (-21:ℝ)*m2 + (10:ℝ)*m3 + (13:ℝ)*m4 + (15:ℝ)*m5 + (24:ℝ)*m6 + (24:ℝ)*m7 + (6:ℝ)*m8 + (4:ℝ)*m9 + (-12:ℝ)*m10 + (-14:ℝ)*m12 + (-12:ℝ)*m14 + (-12:ℝ)*m15 + (-4:ℝ)*m16 + (12:ℝ)*m17 + (-2:ℝ)*m18 + (18:ℝ)*m19 + (-4:ℝ)*m21 + (14:ℝ)*m23 + (-14:ℝ)*m24 + (38:ℝ)*m25 + (6:ℝ)*m26 + (4:ℝ)*m27 + (-38:ℝ)*m28 + (4:ℝ)*m29 + (-2:ℝ)*m30 + (-4:ℝ)*m32 + (-12:ℝ)*m33 + (12:ℝ)*m34 + (8:ℝ)*m35 + (4:ℝ)*m37 + (4:ℝ)*m39 + (-4:ℝ)*m40
    by_contra bad
    exact (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (8:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (21:ℝ)*m0 + (-13:ℝ)*m1 + (37:ℝ)*m2 + (54:ℝ)*m3 + (-13:ℝ)*m4 + (-15:ℝ)*m5 + (-56:ℝ)*m6 + (-56:ℝ)*m7 + (10:ℝ)*m8 + (12:ℝ)*m9 + (12:ℝ)*m10 + (46:ℝ)*m12 + (28:ℝ)*m14 + (108:ℝ)*m15 + (-12:ℝ)*m16 + (-28:ℝ)*m17 + (2:ℝ)*m18 + (-18:ℝ)*m19 + (4:ℝ)*m21 + (-30:ℝ)*m23 + (30:ℝ)*m24 + (-54:ℝ)*m25 + (10:ℝ)*m26 + (-4:ℝ)*m27 + (54:ℝ)*m28 + (-4:ℝ)*m29 + (2:ℝ)*m30 + (-16:ℝ)*m31 + (4:ℝ)*m32 + (12:ℝ)*m33 + (-12:ℝ)*m34 + (-8:ℝ)*m35 + (-4:ℝ)*m37 + (-4:ℝ)*m39 + (4:ℝ)*m40
    by_contra bad
    exact (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (2:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (3:ℝ)*m0 + (-8:ℝ)*m1 + (7:ℝ)*m2 + (13:ℝ)*m3 + (-2:ℝ)*m4 + (-10:ℝ)*m6 + (-7:ℝ)*m7 + (2:ℝ)*m9 + (8:ℝ)*m12 + (4:ℝ)*m14 + (24:ℝ)*m15 + (-4:ℝ)*m16 + (-4:ℝ)*m17 + (-6:ℝ)*m23 + (3:ℝ)*m24 + (-3:ℝ)*m25 + (2:ℝ)*m26 + (-4:ℝ)*m27 + (7:ℝ)*m28 + (-2:ℝ)*m31
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram355
#print axioms Erdos132.NineIntegralGram355.spectrum
