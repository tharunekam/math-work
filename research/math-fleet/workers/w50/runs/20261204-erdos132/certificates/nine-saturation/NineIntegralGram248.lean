import NineGramPencil

namespace Erdos132.NineIntegralGram248
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 248. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x80801066050042b32225451b448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 3) = 0 ∧
    ((1:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 ∧
    ((4:ℝ)*v 0^2 + (-1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 2-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 2)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 4-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 2-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 4-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 2-v 4)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 3-v 5) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 3-v 2)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 3-v 5) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 4) (v 1+v 4-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 4-v 2) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 4-v 0)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 2-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 3-v 4)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 3-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 3-v 2)=0 at m23
  simp only [cofactor,zero] at m23
  have m26 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 4)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 1-v 1) (v 1+v 3-v 5) (v 1+v 3-v 0) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 3-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 3)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 4-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8) (v 2+v 3-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 3-v 0) (v 2+v 1-v 3) (v 2+v 3-v 1) (v 2+v 3-v 3)=0 at m34
  simp only [cofactor,zero] at m34
  have m36 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 3+v 0-v 1) (v 3+v 1-v 5) (v 3+v 4-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 5 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 4-v 2) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 4-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 5 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 3-v 5) (v 1+v 4-v 2) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 4-v 0)=0 at m38
  simp only [cofactor,zero] at m38
  have m43 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 3+v 0-v 2) (v 3+v 1-v 0) (v 3+v 3-v 8)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 2 6 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 0) (v 3+v 0-v 2) (v 3+v 2-v 3) (v 3+v 3-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 2 6 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 3-v 5) (v 1+v 3-v 0) (v 3+v 0-v 2) (v 3+v 3-v 0) (v 3+v 3-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 6 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 4-v 2) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 4-v 1)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 8 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 2-v 8)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 5 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 3+v 0-v 1) (v 3+v 1-v 4) (v 3+v 4-v 0)=0 at m48
  simp only [cofactor,zero] at m48
  have m49 := minor real 1 6 8 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 2-v 4) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 2-v 0) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 2-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c2 : ((1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (72:ℝ)*(((1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (-137:ℝ)*m0 + (-315:ℝ)*m1 + (216:ℝ)*m2 + (-146:ℝ)*m3 + (162:ℝ)*m4 + (-54:ℝ)*m5 + (-83:ℝ)*m6 + (-96:ℝ)*m7 + (-238:ℝ)*m8 + (-71:ℝ)*m9 + (217:ℝ)*m10 + (132:ℝ)*m12 + (-63:ℝ)*m13 + (-223:ℝ)*m14 + (-24:ℝ)*m15 + (24:ℝ)*m16 + (-26:ℝ)*m17 + (-90:ℝ)*m18 + (-96:ℝ)*m19 + (192:ℝ)*m20 + (-72:ℝ)*m21 + (-168:ℝ)*m22 + (72:ℝ)*m23 + (96:ℝ)*m26 + (84:ℝ)*m28 + (204:ℝ)*m30 + (-126:ℝ)*m32 + (-24:ℝ)*m33 + (-6:ℝ)*m43 + (-24:ℝ)*m44 + (-12:ℝ)*m46 + (-36:ℝ)*m47 + (36:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (72:ℝ)*(((-1:ℝ)*v 0 + (-2:ℝ)*v 1 + (1:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (553:ℝ)*m0 + (813:ℝ)*m1 + (-564:ℝ)*m2 + (79:ℝ)*m3 + (-525:ℝ)*m4 + (123:ℝ)*m5 + (355:ℝ)*m6 + (279:ℝ)*m7 + (614:ℝ)*m8 + (124:ℝ)*m9 + (-449:ℝ)*m10 + (6:ℝ)*m11 + (-321:ℝ)*m12 + (225:ℝ)*m13 + (554:ℝ)*m14 + (-36:ℝ)*m16 + (7:ℝ)*m17 + (63:ℝ)*m18 + (273:ℝ)*m19 + (-546:ℝ)*m20 + (96:ℝ)*m21 + (546:ℝ)*m22 + (-96:ℝ)*m23 + (-273:ℝ)*m26 + (-225:ℝ)*m28 + (-18:ℝ)*m29 + (-570:ℝ)*m30 + (72:ℝ)*m31 + (360:ℝ)*m32 + (12:ℝ)*m36 + (-12:ℝ)*m37 + (36:ℝ)*m38 + (-27:ℝ)*m43 + (6:ℝ)*m46 + (18:ℝ)*m47 + (-6:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((1:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (72:ℝ)*(((1:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (-629:ℝ)*m0 + (-1005:ℝ)*m1 + (684:ℝ)*m2 + (-179:ℝ)*m3 + (609:ℝ)*m4 + (-135:ℝ)*m5 + (-353:ℝ)*m6 + (-327:ℝ)*m7 + (-730:ℝ)*m8 + (-188:ℝ)*m9 + (553:ℝ)*m10 + (-6:ℝ)*m11 + (417:ℝ)*m12 + (-249:ℝ)*m13 + (-682:ℝ)*m14 + (-24:ℝ)*m15 + (60:ℝ)*m16 + (-11:ℝ)*m17 + (-99:ℝ)*m18 + (-321:ℝ)*m19 + (642:ℝ)*m20 + (-144:ℝ)*m21 + (-618:ℝ)*m22 + (144:ℝ)*m23 + (321:ℝ)*m26 + (273:ℝ)*m28 + (18:ℝ)*m29 + (690:ℝ)*m30 + (-48:ℝ)*m31 + (-438:ℝ)*m32 + (-24:ℝ)*m33 + (-12:ℝ)*m36 + (12:ℝ)*m37 + (-36:ℝ)*m38 + (3:ℝ)*m43 + (-24:ℝ)*m44 + (-30:ℝ)*m46 + (-18:ℝ)*m47 + (6:ℝ)*m48 + (36:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (72:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (24:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (207:ℝ)*m0 + (325:ℝ)*m1 + (-220:ℝ)*m2 + (52:ℝ)*m3 + (-210:ℝ)*m4 + (38:ℝ)*m5 + (104:ℝ)*m6 + (102:ℝ)*m7 + (234:ℝ)*m8 + (66:ℝ)*m9 + (-184:ℝ)*m10 + (3:ℝ)*m11 + (-138:ℝ)*m12 + (74:ℝ)*m13 + (204:ℝ)*m14 + (20:ℝ)*m15 + (-12:ℝ)*m16 + (-20:ℝ)*m17 + (60:ℝ)*m18 + (99:ℝ)*m19 + (-202:ℝ)*m20 + (40:ℝ)*m21 + (182:ℝ)*m22 + (-36:ℝ)*m23 + (-99:ℝ)*m26 + (4:ℝ)*m27 + (-97:ℝ)*m28 + (2:ℝ)*m29 + (-228:ℝ)*m30 + (16:ℝ)*m31 + (146:ℝ)*m32 + (16:ℝ)*m33 + (-8:ℝ)*m34 + (12:ℝ)*m36 + (-12:ℝ)*m37 + (12:ℝ)*m38 + (-4:ℝ)*m43 + (16:ℝ)*m44 + (-8:ℝ)*m45 + (8:ℝ)*m46 + (24:ℝ)*m47 + (-12:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (24:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c1 : ((4:ℝ)*v 0^2 + (-1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
    have vanishes : (144:ℝ)*(((4:ℝ)*v 0^2 + (-1:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2)*v 0) = 0 := by
      linear_combination (-2617:ℝ)*m0 + (-4089:ℝ)*m1 + (2832:ℝ)*m2 + (-676:ℝ)*m3 + (2544:ℝ)*m4 + (-528:ℝ)*m5 + (-1471:ℝ)*m6 + (-1332:ℝ)*m7 + (-2888:ℝ)*m8 + (-757:ℝ)*m9 + (2291:ℝ)*m10 + (-24:ℝ)*m11 + (1716:ℝ)*m12 + (-981:ℝ)*m13 + (-2693:ℝ)*m14 + (-144:ℝ)*m15 + (288:ℝ)*m16 + (44:ℝ)*m17 + (-468:ℝ)*m18 + (-1308:ℝ)*m19 + (2616:ℝ)*m20 + (-528:ℝ)*m21 + (-2472:ℝ)*m22 + (528:ℝ)*m23 + (1308:ℝ)*m26 + (1188:ℝ)*m28 + (72:ℝ)*m29 + (2784:ℝ)*m30 + (-192:ℝ)*m31 + (-1824:ℝ)*m32 + (-144:ℝ)*m33 + (-48:ℝ)*m36 + (-24:ℝ)*m37 + (-144:ℝ)*m38 + (-144:ℝ)*m44 + (-96:ℝ)*m46 + (-144:ℝ)*m47 + (96:ℝ)*m48 + (144:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (144:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram248
#print axioms Erdos132.NineIntegralGram248.spectrum
