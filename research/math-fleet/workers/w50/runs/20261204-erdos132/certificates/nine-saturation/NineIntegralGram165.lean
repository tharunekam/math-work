import NineGramPencil

namespace Erdos132.NineIntegralGram165
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 165. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x61b09061a8e26e2b224ed523408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 0+v 0-v 5) (v 0+v 1-v 5) (v 0+v 2-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 0+v 0-v 5) (v 0+v 1-v 5) (v 0+v 3-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 0+v 0-v 5) (v 0+v 1-v 5) (v 0+v 4-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 0+v 0-v 5) (v 0+v 1-v 5) (v 0+v 4-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 0+v 0-v 5) (v 0+v 1-v 5) (v 0+v 2-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 2-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 0+v 0-v 5) (v 0+v 0-v 8) (v 0+v 3-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m9 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 0+v 0-v 5) (v 0+v 2-v 4) (v 0+v 3-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 0+v 0-v 5) (v 0+v 2-v 4) (v 0+v 4-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 0+v 0-v 5) (v 0+v 2-v 4) (v 0+v 4-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 4) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 2-v 2) (v 0+v 0-v 5) (v 0+v 2-v 4) (v 0+v 2-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 0+v 4-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 0+v 4-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 2-v 2) (v 0+v 0-v 5) (v 0+v 3-v 3) (v 0+v 2-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 0+v 1-v 5) (v 0+v 2-v 4) (v 0+v 3-v 3)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 0+v 1-v 5) (v 0+v 2-v 4) (v 0+v 4-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 4-v 2) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 0+v 2-v 4) (v 0+v 3-v 3) (v 0+v 4-v 4)=0 at m18
  unfold cofactor at m18
  have m19 := minor real 1 2 3 4 5 8
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 1+v 2-v 2) (v 0+v 2-v 4) (v 0+v 3-v 3) (v 0+v 2-v 3)=0 at m19
  unfold cofactor at m19
  have m20 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 3-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 4-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 1-v 2) (v 2+v 2-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 0-v 4) (v 2+v 3-v 0)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 4) (v 1+v 0-v 5) (v 1+v 2-v 2) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 2) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 1+v 0-v 5) (v 1+v 3-v 4) (v 1+v 2-v 2) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 4-v 3) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 4-v 3) (v 2+v 4-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m35 := minor real 1 2 4 2 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 2 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 2) (v 1+v 4-v 3) (v 2+v 1-v 2) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 4-v 2) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 4 5 7
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 2-v 2) (v 1+v 3-v 4) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m42 := minor real 1 3 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 0-v 5) (v 0+v 2-v 4) (v 0+v 3-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 3 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 2) (v 0+v 0-v 5) (v 0+v 2-v 4) (v 0+v 4-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 3 4 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 4-v 2) (v 0+v 2-v 4) (v 0+v 3-v 3) (v 0+v 4-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 3+v 0-v 2) (v 3+v 2-v 0) (v 3+v 3-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 4 5 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 3+v 0-v 2) (v 3+v 2-v 0) (v 3+v 4-v 0)=0 at m46
  simp only [cofactor,zero] at m46
  have c1 : ((-4:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (24:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (-71:ℝ)*m1 + (6:ℝ)*m2 + (39:ℝ)*m3 + (33:ℝ)*m4 + (-7:ℝ)*m5 + (-4:ℝ)*m6 + (4:ℝ)*m7 + (-200:ℝ)*m9 + (61:ℝ)*m10 + (-102:ℝ)*m11 + (97:ℝ)*m12 + (-85:ℝ)*m13 + (4:ℝ)*m14 + (-33:ℝ)*m15 + (34:ℝ)*m16 + (26:ℝ)*m17 + (78:ℝ)*m18 + (78:ℝ)*m19 + (24:ℝ)*m20 + (-12:ℝ)*m21 + (-24:ℝ)*m23 + (-12:ℝ)*m24 + (12:ℝ)*m25 + (6:ℝ)*m26 + (27:ℝ)*m27 + (90:ℝ)*m28 + (-39:ℝ)*m29 + (-33:ℝ)*m30 + (-6:ℝ)*m31 + (21:ℝ)*m32 + (-24:ℝ)*m33 + (-36:ℝ)*m35 + (-72:ℝ)*m42 + (-36:ℝ)*m45 + (72:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (144:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (-752:ℝ)*m1 + (-1482:ℝ)*m2 + (828:ℝ)*m3 + (-612:ℝ)*m4 + (2018:ℝ)*m5 + (14:ℝ)*m6 + (-14:ℝ)*m7 + (-2310:ℝ)*m9 + (1387:ℝ)*m10 + (1046:ℝ)*m11 + (37:ℝ)*m12 + (-1063:ℝ)*m13 + (-14:ℝ)*m14 + (-2295:ℝ)*m15 + (1042:ℝ)*m16 + (-616:ℝ)*m17 + (2790:ℝ)*m18 + (2790:ℝ)*m19 + (18:ℝ)*m20 + (-180:ℝ)*m21 + (396:ℝ)*m22 + (-288:ℝ)*m23 + (-72:ℝ)*m24 + (180:ℝ)*m25 + (-474:ℝ)*m26 + (-561:ℝ)*m27 + (1482:ℝ)*m28 + (-339:ℝ)*m29 + (-1557:ℝ)*m30 + (306:ℝ)*m31 + (33:ℝ)*m32 + (-1776:ℝ)*m33 + (-180:ℝ)*m35 + (216:ℝ)*m36 + (-432:ℝ)*m37 + (288:ℝ)*m38 + (-576:ℝ)*m42 + (432:ℝ)*m43 + (-432:ℝ)*m44 + (-126:ℝ)*m45 + (360:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (144:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (-686:ℝ)*m1 + (-1662:ℝ)*m2 + (810:ℝ)*m3 + (-738:ℝ)*m4 + (2276:ℝ)*m5 + (38:ℝ)*m6 + (-38:ℝ)*m7 + (-2310:ℝ)*m9 + (1237:ℝ)*m10 + (1610:ℝ)*m11 + (-329:ℝ)*m12 + (-1345:ℝ)*m13 + (-38:ℝ)*m14 + (-2889:ℝ)*m15 + (1126:ℝ)*m16 + (-772:ℝ)*m17 + (3330:ℝ)*m18 + (3330:ℝ)*m19 + (-198:ℝ)*m20 + (36:ℝ)*m21 + (396:ℝ)*m22 + (-288:ℝ)*m23 + (144:ℝ)*m24 + (-36:ℝ)*m25 + (-654:ℝ)*m26 + (-651:ℝ)*m27 + (1230:ℝ)*m28 + (-465:ℝ)*m29 + (-1719:ℝ)*m30 + (198:ℝ)*m31 + (267:ℝ)*m32 + (-1920:ℝ)*m33 + (36:ℝ)*m35 + (216:ℝ)*m36 + (-432:ℝ)*m37 + (288:ℝ)*m38 + (-144:ℝ)*m42 + (432:ℝ)*m43 + (-432:ℝ)*m44 + (90:ℝ)*m45 + (-72:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-7:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (144:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (-854:ℝ)*m1 + (-1374:ℝ)*m2 + (882:ℝ)*m3 + (-522:ℝ)*m4 + (1868:ℝ)*m5 + (-10:ℝ)*m6 + (10:ℝ)*m7 + (-2670:ℝ)*m9 + (1393:ℝ)*m10 + (842:ℝ)*m11 + (259:ℝ)*m12 + (-1069:ℝ)*m13 + (10:ℝ)*m14 + (-2133:ℝ)*m15 + (1030:ℝ)*m16 + (-532:ℝ)*m17 + (2682:ℝ)*m18 + (2682:ℝ)*m19 + (234:ℝ)*m20 + (-396:ℝ)*m21 + (396:ℝ)*m22 + (-288:ℝ)*m23 + (-288:ℝ)*m24 + (396:ℝ)*m25 + (-294:ℝ)*m26 + (-255:ℝ)*m27 + (1734:ℝ)*m28 + (-429:ℝ)*m29 + (-1611:ℝ)*m30 + (414:ℝ)*m31 + (15:ℝ)*m32 + (-1632:ℝ)*m33 + (-396:ℝ)*m35 + (216:ℝ)*m36 + (-432:ℝ)*m37 + (288:ℝ)*m38 + (-1008:ℝ)*m42 + (432:ℝ)*m43 + (-432:ℝ)*m44 + (-342:ℝ)*m45 + (792:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (24:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (-55:ℝ)*m1 + (-10:ℝ)*m2 + (35:ℝ)*m3 + (13:ℝ)*m4 + (17:ℝ)*m5 + (-4:ℝ)*m6 + (4:ℝ)*m7 + (-136:ℝ)*m9 + (41:ℝ)*m10 + (-46:ℝ)*m11 + (53:ℝ)*m12 + (-41:ℝ)*m13 + (4:ℝ)*m14 + (-21:ℝ)*m15 + (26:ℝ)*m16 + (10:ℝ)*m17 + (54:ℝ)*m18 + (54:ℝ)*m19 + (48:ℝ)*m20 + (-36:ℝ)*m21 + (-24:ℝ)*m23 + (-36:ℝ)*m24 + (36:ℝ)*m25 + (6:ℝ)*m26 + (39:ℝ)*m27 + (66:ℝ)*m28 + (-3:ℝ)*m29 + (-45:ℝ)*m30 + (18:ℝ)*m31 + (-15:ℝ)*m32 + (-24:ℝ)*m33 + (-36:ℝ)*m35 + (-72:ℝ)*m42 + (-36:ℝ)*m45 + (72:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram165
#print axioms Erdos132.NineIntegralGram165.spectrum
