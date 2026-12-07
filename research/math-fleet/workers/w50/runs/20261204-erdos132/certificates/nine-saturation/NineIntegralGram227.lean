import NineGramPencil

namespace Erdos132.NineIntegralGram227
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 227. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4926686594114c40e85612c3448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (4:ℝ)*v 2) = 0 ∧
    ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-13:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 4) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 2-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 3-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 0-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 3-v 1)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 1+v 1-v 0) (v 1+v 1-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 3-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 0-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 3-v 1)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 1+v 2-v 2) (v 1+v 1-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 0-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 3-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 1-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 0-v 4) (v 1+v 0-v 2) (v 1+v 3-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 1) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 1+v 1-v 8) (v 1+v 1-v 0) (v 1+v 2-v 4) (v 1+v 1-v 0) (v 1+v 1-v 8) (v 1+v 2-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 1-v 0) (v 1+v 2-v 2) (v 1+v 3-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 0-v 3) (v 1+v 1-v 0) (v 1+v 2-v 2) (v 1+v 0-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 1) (v 0+v 2-v 5) (v 0+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 1-v 0) (v 1+v 2-v 2) (v 1+v 3-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m22 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 1) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 1-v 0) (v 1+v 3-v 0) (v 1+v 0-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 1+v 0-v 2)=0 at m23
  unfold cofactor at m23
  have m24 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 3-v 5) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 1+v 2-v 2) (v 1+v 3-v 0) (v 1+v 3-v 1)=0 at m24
  unfold cofactor at m24
  have m26 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 2-v 5) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 2-v 4) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 2-v 2) (v 1+v 0-v 2) (v 1+v 3-v 1)=0 at m26
  unfold cofactor at m26
  have m27 := minor real 1 2 3 5 6 7
  change cofactor (v 0+v 3-v 2) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 3-v 1)=0 at m27
  unfold cofactor at m27
  have m28 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 2-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 3-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 0-v 3)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 1-v 4) (v 2+v 1-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 2-v 4) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 2-v 8)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 3-v 0) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 3-v 1)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 0-v 3) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 0-v 3)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 1-v 0) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 1-v 2) (v 2+v 1-v 5)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 3-v 0) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 0-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m38
  simp only [cofactor,zero] at m38
  have m40 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 1-v 3) (v 1+v 0-v 1) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 1-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 0-v 3) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 0-v 3)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 5) (v 1+v 0-v 1) (v 1+v 3-v 0) (v 1+v 3-v 2) (v 2+v 0-v 5) (v 2+v 3-v 1) (v 2+v 3-v 0)=0 at m42
  simp only [cofactor,zero] at m42
  have m47 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 3-v 2) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 3-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 1) (v 0+v 0-v 0) (v 1+v 0-v 1) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 0-v 1)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-1:ℝ)*v 0 + (4:ℝ)*v 1) = 0 := by
    have vanishes : (24:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (-66:ℝ)*m0 + (-29:ℝ)*m1 + (-52:ℝ)*m2 + (258:ℝ)*m3 + (30:ℝ)*m4 + (36:ℝ)*m5 + (-118:ℝ)*m7 + (58:ℝ)*m8 + (58:ℝ)*m9 + (-130:ℝ)*m10 + (118:ℝ)*m12 + (-42:ℝ)*m13 + (-58:ℝ)*m14 + (-118:ℝ)*m15 + (76:ℝ)*m16 + (23:ℝ)*m17 + (-24:ℝ)*m18 + (202:ℝ)*m19 + (24:ℝ)*m20 + (-12:ℝ)*m22 + (10:ℝ)*m28 + (-6:ℝ)*m29 + (-42:ℝ)*m30 + (-10:ℝ)*m31 + (-44:ℝ)*m32 + (-138:ℝ)*m34 + (184:ℝ)*m35 + (92:ℝ)*m36 + (12:ℝ)*m47 + (24:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (4:ℝ)*v 2) = 0 := by
    have vanishes : (48:ℝ)*(((-7:ℝ)*v 0 + (4:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (-234:ℝ)*m0 + (141:ℝ)*m1 + (-56:ℝ)*m2 + (538:ℝ)*m3 + (46:ℝ)*m4 + (116:ℝ)*m5 + (-370:ℝ)*m7 + (134:ℝ)*m8 + (134:ℝ)*m9 + (38:ℝ)*m10 + (370:ℝ)*m12 + (-194:ℝ)*m13 + (-126:ℝ)*m14 + (-370:ℝ)*m15 + (176:ℝ)*m16 + (69:ℝ)*m17 + (-72:ℝ)*m18 + (230:ℝ)*m19 + (72:ℝ)*m20 + (24:ℝ)*m22 + (32:ℝ)*m23 + (24:ℝ)*m24 + (24:ℝ)*m26 + (8:ℝ)*m27 + (-50:ℝ)*m28 + (-26:ℝ)*m29 + (82:ℝ)*m30 + (50:ℝ)*m31 + (-36:ℝ)*m32 + (-142:ℝ)*m34 + (256:ℝ)*m35 + (132:ℝ)*m36 + (24:ℝ)*m37 + (16:ℝ)*m41 + (24:ℝ)*m42 + (-24:ℝ)*m47 + (-48:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-3:ℝ)*v 0 + (4:ℝ)*v 3) = 0 := by
    have vanishes : (48:ℝ)*(((-3:ℝ)*v 0 + (4:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (-130:ℝ)*m0 + (-95:ℝ)*m1 + (-152:ℝ)*m2 + (642:ℝ)*m3 + (54:ℝ)*m4 + (68:ℝ)*m5 + (-282:ℝ)*m7 + (158:ℝ)*m8 + (158:ℝ)*m9 + (-466:ℝ)*m10 + (282:ℝ)*m12 + (-90:ℝ)*m13 + (-150:ℝ)*m14 + (-282:ℝ)*m15 + (192:ℝ)*m16 + (73:ℝ)*m17 + (-40:ℝ)*m18 + (606:ℝ)*m19 + (40:ℝ)*m20 + (24:ℝ)*m22 + (-8:ℝ)*m24 + (-8:ℝ)*m26 + (8:ℝ)*m27 + (70:ℝ)*m28 + (-2:ℝ)*m29 + (-230:ℝ)*m30 + (-70:ℝ)*m31 + (-180:ℝ)*m32 + (-422:ℝ)*m34 + (544:ℝ)*m35 + (276:ℝ)*m36 + (-8:ℝ)*m37 + (16:ℝ)*m41 + (-8:ℝ)*m42 + (-24:ℝ)*m47 + (144:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (24:ℝ)*(((-9:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (-186:ℝ)*m0 + (135:ℝ)*m1 + (-68:ℝ)*m2 + (474:ℝ)*m3 + (38:ℝ)*m4 + (84:ℝ)*m5 + (-318:ℝ)*m7 + (114:ℝ)*m8 + (114:ℝ)*m9 + (6:ℝ)*m10 + (318:ℝ)*m12 + (-194:ℝ)*m13 + (-114:ℝ)*m14 + (-318:ℝ)*m15 + (124:ℝ)*m16 + (75:ℝ)*m17 + (-24:ℝ)*m18 + (130:ℝ)*m19 + (24:ℝ)*m20 + (36:ℝ)*m22 + (-30:ℝ)*m28 + (18:ℝ)*m29 + (30:ℝ)*m30 + (30:ℝ)*m31 + (-60:ℝ)*m32 + (-130:ℝ)*m34 + (216:ℝ)*m35 + (108:ℝ)*m36 + (-36:ℝ)*m47 + (-72:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-13:ℝ)*v 0 + (4:ℝ)*v 5) = 0 := by
    have vanishes : (168:ℝ)*(((-13:ℝ)*v 0 + (4:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (-1638:ℝ)*m0 + (1765:ℝ)*m1 + (-620:ℝ)*m2 + (3790:ℝ)*m3 + (266:ℝ)*m4 + (828:ℝ)*m5 + (-2826:ℝ)*m7 + (1206:ℝ)*m8 + (1142:ℝ)*m9 + (602:ℝ)*m10 + (64:ℝ)*m11 + (2826:ℝ)*m12 + (-1822:ℝ)*m13 + (-1222:ℝ)*m14 + (-2826:ℝ)*m15 + (1004:ℝ)*m16 + (585:ℝ)*m17 + (-200:ℝ)*m18 + (1078:ℝ)*m19 + (200:ℝ)*m20 + (252:ℝ)*m22 + (48:ℝ)*m23 + (32:ℝ)*m24 + (64:ℝ)*m26 + (-16:ℝ)*m27 + (-282:ℝ)*m28 + (-202:ℝ)*m29 + (314:ℝ)*m30 + (378:ℝ)*m31 + (-788:ℝ)*m32 + (64:ℝ)*m33 + (-950:ℝ)*m34 + (1848:ℝ)*m35 + (1092:ℝ)*m36 + (128:ℝ)*m37 + (128:ℝ)*m38 + (64:ℝ)*m40 + (-32:ℝ)*m41 + (-252:ℝ)*m47 + (-504:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (168:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram227
#print axioms Erdos132.NineIntegralGram227.spectrum
