import NineGramPencil

namespace Erdos132.NineIntegralGram387
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 387. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4d2a9589a513893694b1a71b488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (4:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 1 + (2:ℝ)*v 3) = 0 ∧
    ((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (2:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 1 + (2:ℝ)*v 5) = 0 ∧
    ((4:ℝ)*v 0^2 + (-20:ℝ)*v 0*v 1 + (13:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 4-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 4-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 3)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 3-v 4) (v 2+v 3-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 5) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 3) (v 2+v 0-v 3) (v 2+v 3-v 4) (v 2+v 3-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 4) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 4-v 2)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 3) (v 2+v 0-v 3) (v 2+v 3-v 2) (v 2+v 3-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 3-v 3) (v 2+v 0-v 3) (v 2+v 4-v 2) (v 2+v 3-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 2-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 2-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 4-v 2)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 3-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 4) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 4-v 2)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 4) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 3) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 3-v 3)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 5) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 2) (v 2+v 1-v 3) (v 2+v 3-v 4) (v 2+v 3-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 3) (v 2+v 1-v 3) (v 2+v 3-v 4) (v 2+v 3-v 3)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 4) (v 0+v 3-v 5) (v 1+v 2-v 3) (v 1+v 2-v 3) (v 1+v 3-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m33
  simp only [cofactor,zero] at m33
  have m35 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 4-v 5)=0 at m35
  simp only [cofactor,zero] at m35
  have m39 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have m41 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 3-v 4)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 2) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 4-v 5)=0 at m42
  simp only [cofactor,zero] at m42
  have m47 := minor real 1 3 8 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 3) (v 3+v 0-v 2) (v 3+v 2-v 3) (v 3+v 3-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m49 := minor real 2 3 4 2 3 4
  change cofactor (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 2-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 1-v 3) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c2 : ((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (6:ℝ)*(((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (4:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-24:ℝ)*m1 + (30:ℝ)*m2 + (54:ℝ)*m3 + (-30:ℝ)*m4 + (-30:ℝ)*m5 + (-14:ℝ)*m6 + (30:ℝ)*m7 + (10:ℝ)*m8 + (-4:ℝ)*m9 + (-28:ℝ)*m10 + (-22:ℝ)*m12 + (26:ℝ)*m13 + (-30:ℝ)*m14 + (-30:ℝ)*m15 + (90:ℝ)*m17 + (4:ℝ)*m18 + (-4:ℝ)*m19 + (-4:ℝ)*m20 + (6:ℝ)*m21 + (-15:ℝ)*m22 + (-21:ℝ)*m23 + (15:ℝ)*m24 + (15:ℝ)*m25 + (-15:ℝ)*m26 + (33:ℝ)*m27 + (-45:ℝ)*m28 + (45:ℝ)*m29 + (30:ℝ)*m30 + (-90:ℝ)*m32 + (3:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (6:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-1:ℝ)*v 1 + (2:ℝ)*v 3) = 0 := by
    have vanishes : (2:ℝ)*(((-1:ℝ)*v 1 + (2:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (8:ℝ)*m1 + (-18:ℝ)*m2 + (-26:ℝ)*m3 + (18:ℝ)*m4 + (18:ℝ)*m5 + (6:ℝ)*m6 + (-18:ℝ)*m7 + (-2:ℝ)*m8 + (4:ℝ)*m9 + (12:ℝ)*m10 + (10:ℝ)*m12 + (-14:ℝ)*m13 + (18:ℝ)*m14 + (18:ℝ)*m15 + (-54:ℝ)*m17 + (-4:ℝ)*m18 + (4:ℝ)*m19 + (4:ℝ)*m20 + (-2:ℝ)*m21 + (9:ℝ)*m22 + (11:ℝ)*m23 + (-9:ℝ)*m24 + (-9:ℝ)*m25 + (9:ℝ)*m26 + (-15:ℝ)*m27 + (27:ℝ)*m28 + (-27:ℝ)*m29 + (-18:ℝ)*m30 + (54:ℝ)*m32 + (1:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (2:ℝ)*v 4) = 0 := by
    have vanishes : (90:ℝ)*(((-2:ℝ)*v 0 + (1:ℝ)*v 1 + (2:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-60:ℝ)*m0 + (-300:ℝ)*m1 + (846:ℝ)*m2 + (1242:ℝ)*m3 + (-702:ℝ)*m4 + (-966:ℝ)*m5 + (-226:ℝ)*m6 + (846:ℝ)*m7 + (62:ℝ)*m8 + (-320:ℝ)*m9 + (-572:ℝ)*m10 + (-458:ℝ)*m12 + (730:ℝ)*m13 + (-678:ℝ)*m14 + (-846:ℝ)*m15 + (2538:ℝ)*m17 + (116:ℝ)*m18 + (-116:ℝ)*m19 + (-116:ℝ)*m20 + (54:ℝ)*m21 + (-423:ℝ)*m22 + (-489:ℝ)*m23 + (447:ℝ)*m24 + (411:ℝ)*m25 + (-423:ℝ)*m26 + (765:ℝ)*m27 + (-1269:ℝ)*m28 + (1161:ℝ)*m29 + (846:ℝ)*m30 + (-2538:ℝ)*m32 + (60:ℝ)*m39 + (-60:ℝ)*m41 + (-45:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (90:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (3:ℝ)*v 1 + (2:ℝ)*v 5) = 0 := by
    have vanishes : (30:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 1 + (2:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (-40:ℝ)*m0 + (-720:ℝ)*m1 + (1622:ℝ)*m2 + (2494:ℝ)*m3 + (-1494:ℝ)*m4 + (-1842:ℝ)*m5 + (-562:ℝ)*m6 + (1562:ℝ)*m7 + (214:ℝ)*m8 + (-560:ℝ)*m9 + (-824:ℝ)*m10 + (100:ℝ)*m11 + (-966:ℝ)*m12 + (1390:ℝ)*m13 + (-1666:ℝ)*m14 + (-1642:ℝ)*m15 + (4886:ℝ)*m17 + (332:ℝ)*m18 + (-332:ℝ)*m19 + (-332:ℝ)*m20 + (58:ℝ)*m21 + (-791:ℝ)*m22 + (-793:ℝ)*m23 + (939:ℝ)*m24 + (587:ℝ)*m25 + (-851:ℝ)*m26 + (1385:ℝ)*m27 + (-2493:ℝ)*m28 + (2477:ℝ)*m29 + (1642:ℝ)*m30 + (-4886:ℝ)*m32 + (20:ℝ)*m33 + (20:ℝ)*m35 + (10:ℝ)*m39 + (-20:ℝ)*m41 + (-20:ℝ)*m42 + (-15:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (30:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c1 : ((4:ℝ)*v 0^2 + (-20:ℝ)*v 0*v 1 + (13:ℝ)*v 1^2) = 0 := by
    have vanishes : (12:ℝ)*(((4:ℝ)*v 0^2 + (-20:ℝ)*v 0*v 1 + (13:ℝ)*v 1^2)*v 2) = 0 := by
      linear_combination (33:ℝ)*m0 + (1344:ℝ)*m1 + (-3156:ℝ)*m2 + (-4902:ℝ)*m3 + (3156:ℝ)*m4 + (3492:ℝ)*m5 + (1052:ℝ)*m6 + (-3156:ℝ)*m7 + (-244:ℝ)*m8 + (808:ℝ)*m9 + (1612:ℝ)*m10 + (1540:ℝ)*m12 + (-2348:ℝ)*m13 + (3156:ℝ)*m14 + (3156:ℝ)*m15 + (-9468:ℝ)*m17 + (-808:ℝ)*m18 + (808:ℝ)*m19 + (808:ℝ)*m20 + (-102:ℝ)*m21 + (1578:ℝ)*m22 + (1278:ℝ)*m23 + (-1980:ℝ)*m24 + (-1008:ℝ)*m25 + (1578:ℝ)*m26 + (-2310:ℝ)*m27 + (4734:ℝ)*m28 + (-4734:ℝ)*m29 + (-3156:ℝ)*m30 + (9468:ℝ)*m32 + (12:ℝ)*m47 + (39:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero bad nz2)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram387
#print axioms Erdos132.NineIntegralGram387.spectrum
