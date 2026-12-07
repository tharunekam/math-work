import NineGramPencil

namespace Erdos132.NineIntegralGram036
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 36. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb40a9576aaca75c0d3a216d2240 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 1-v 0) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 1-v 4) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 1-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 2-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 2-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 3-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 0-v 0) (v 1+v 3-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 3-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 2-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 2)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 3-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 1-v 0) (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 3-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 5 6 7
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 1+v 2-v 3) (v 1+v 2-v 5) (v 1+v 3-v 2)=0 at m19
  unfold cofactor at m19
  have m20 := minor real 1 2 3 5 6 8
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 1+v 2-v 3) (v 1+v 2-v 5) (v 1+v 3-v 5)=0 at m20
  unfold cofactor at m20
  have m21 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 2+v 0-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 2-v 5) (v 2+v 0-v 5) (v 2+v 0-v 3) (v 2+v 2-v 2)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 3) (v 2+v 0-v 5) (v 2+v 0-v 3) (v 2+v 3-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 5 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 0-v 8) (v 0+v 3-v 2) (v 2+v 0-v 5) (v 2+v 0-v 3) (v 2+v 3-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 5 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 2-v 5) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 5 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 3-v 3) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 3-v 5)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 5 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 2+v 0-v 5) (v 2+v 1-v 3) (v 2+v 3-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 5) (v 0+v 0-v 1) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 5 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 3) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 5 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 5 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 5 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 5 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 2+v 0-v 5) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m34
  simp only [cofactor,zero] at m34
  have m36 := minor real 1 2 5 2 5 6
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 2-v 3) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 5 2 5 7
  change cofactor (v 0+v 0-v 1) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m37
  simp only [cofactor,zero] at m37
  have m41 := minor real 1 2 5 5 6 7
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 5 5 6 8
  change cofactor (v 0+v 2-v 5) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 0+v 2-v 3) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 5 5 7 8
  change cofactor (v 0+v 2-v 5) (v 0+v 3-v 2) (v 0+v 3-v 3) (v 0+v 2-v 3) (v 0+v 3-v 3) (v 0+v 3-v 2) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 3-v 0)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 3 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 5) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 2+v 0-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 5 6 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 2-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 5 6 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 2) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 5) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 5 6 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 5) (v 0+v 3-v 3) (v 2+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (96:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (-621:ℝ)*m0 + (-227:ℝ)*m1 + (462:ℝ)*m2 + (-488:ℝ)*m3 + (728:ℝ)*m4 + (728:ℝ)*m5 + (-394:ℝ)*m7 + (-754:ℝ)*m8 + (-754:ℝ)*m9 + (394:ℝ)*m10 + (40:ℝ)*m11 + (-328:ℝ)*m12 + (-552:ℝ)*m13 + (-608:ℝ)*m14 + (-368:ℝ)*m15 + (-107:ℝ)*m16 + (404:ℝ)*m17 + (204:ℝ)*m18 + (384:ℝ)*m19 + (168:ℝ)*m20 + (16:ℝ)*m21 + (80:ℝ)*m22 + (-112:ℝ)*m23 + (56:ℝ)*m24 + (112:ℝ)*m25 + (-40:ℝ)*m26 + (-184:ℝ)*m27 + (56:ℝ)*m28 + (56:ℝ)*m29 + (-24:ℝ)*m30 + (264:ℝ)*m31 + (-264:ℝ)*m32 + (-312:ℝ)*m33 + (-96:ℝ)*m34 + (144:ℝ)*m36 + (-384:ℝ)*m37 + (72:ℝ)*m42 + (-72:ℝ)*m43 + (60:ℝ)*m44 + (56:ℝ)*m45 + (-144:ℝ)*m46 + (144:ℝ)*m47 + (144:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (192:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-1578:ℝ)*m0 + (-476:ℝ)*m1 + (1290:ℝ)*m2 + (-1034:ℝ)*m3 + (1880:ℝ)*m4 + (1880:ℝ)*m5 + (-1102:ℝ)*m7 + (-1624:ℝ)*m8 + (-1624:ℝ)*m9 + (1102:ℝ)*m10 + (88:ℝ)*m11 + (-772:ℝ)*m12 + (-1008:ℝ)*m13 + (-1208:ℝ)*m14 + (-860:ℝ)*m15 + (-302:ℝ)*m16 + (1232:ℝ)*m17 + (408:ℝ)*m18 + (960:ℝ)*m19 + (192:ℝ)*m20 + (292:ℝ)*m21 + (-184:ℝ)*m22 + (-400:ℝ)*m23 + (200:ℝ)*m24 + (400:ℝ)*m25 + (-88:ℝ)*m26 + (-712:ℝ)*m27 + (200:ℝ)*m28 + (200:ℝ)*m29 + (384:ℝ)*m30 + (384:ℝ)*m31 + (-336:ℝ)*m32 + (-96:ℝ)*m33 + (-480:ℝ)*m34 + (-48:ℝ)*m36 + (-1104:ℝ)*m37 + (-288:ℝ)*m41 + (384:ℝ)*m42 + (87:ℝ)*m44 + (200:ℝ)*m45 + (-192:ℝ)*m46 + (288:ℝ)*m47 + (288:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (96:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (-1293:ℝ)*m0 + (-445:ℝ)*m1 + (996:ℝ)*m2 + (-994:ℝ)*m3 + (1516:ℝ)*m4 + (1516:ℝ)*m5 + (-848:ℝ)*m7 + (-1514:ℝ)*m8 + (-1514:ℝ)*m9 + (848:ℝ)*m10 + (80:ℝ)*m11 + (-692:ℝ)*m12 + (-1080:ℝ)*m13 + (-1216:ℝ)*m14 + (-772:ℝ)*m15 + (-223:ℝ)*m16 + (868:ℝ)*m17 + (348:ℝ)*m18 + (768:ℝ)*m19 + (312:ℝ)*m20 + (116:ℝ)*m21 + (40:ℝ)*m22 + (-272:ℝ)*m23 + (136:ℝ)*m24 + (272:ℝ)*m25 + (-80:ℝ)*m26 + (-464:ℝ)*m27 + (136:ℝ)*m28 + (136:ℝ)*m29 + (120:ℝ)*m30 + (504:ℝ)*m31 + (-432:ℝ)*m32 + (-456:ℝ)*m33 + (-288:ℝ)*m34 + (120:ℝ)*m36 + (-840:ℝ)*m37 + (-144:ℝ)*m41 + (264:ℝ)*m42 + (-72:ℝ)*m43 + (111:ℝ)*m44 + (136:ℝ)*m45 + (-240:ℝ)*m46 + (288:ℝ)*m47 + (288:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-4:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (96:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-597:ℝ)*m0 + (-217:ℝ)*m1 + (480:ℝ)*m2 + (-502:ℝ)*m3 + (700:ℝ)*m4 + (700:ℝ)*m5 + (-380:ℝ)*m7 + (-722:ℝ)*m8 + (-722:ℝ)*m9 + (380:ℝ)*m10 + (56:ℝ)*m11 + (-332:ℝ)*m12 + (-432:ℝ)*m13 + (-520:ℝ)*m14 + (-388:ℝ)*m15 + (-103:ℝ)*m16 + (460:ℝ)*m17 + (204:ℝ)*m18 + (384:ℝ)*m19 + (168:ℝ)*m20 + (-52:ℝ)*m21 + (184:ℝ)*m22 + (-32:ℝ)*m23 + (16:ℝ)*m24 + (152:ℝ)*m25 + (-80:ℝ)*m26 + (-224:ℝ)*m27 + (64:ℝ)*m28 + (40:ℝ)*m29 + (-24:ℝ)*m30 + (264:ℝ)*m31 + (-264:ℝ)*m32 + (-312:ℝ)*m33 + (-96:ℝ)*m34 + (144:ℝ)*m36 + (-384:ℝ)*m37 + (72:ℝ)*m42 + (-72:ℝ)*m43 + (57:ℝ)*m44 + (64:ℝ)*m45 + (-144:ℝ)*m46 + (144:ℝ)*m47 + (144:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (192:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (384:ℝ)*m0 + (202:ℝ)*m1 + (30:ℝ)*m2 + (22:ℝ)*m3 + (-472:ℝ)*m4 + (-472:ℝ)*m5 + (182:ℝ)*m7 + (524:ℝ)*m8 + (524:ℝ)*m9 + (-182:ℝ)*m10 + (136:ℝ)*m11 + (44:ℝ)*m12 + (288:ℝ)*m13 + (136:ℝ)*m14 + (-92:ℝ)*m15 + (88:ℝ)*m16 + (-472:ℝ)*m17 + (-960:ℝ)*m18 + (-192:ℝ)*m19 + (-528:ℝ)*m20 + (580:ℝ)*m21 + (-856:ℝ)*m22 + (-304:ℝ)*m23 + (152:ℝ)*m24 + (304:ℝ)*m25 + (-136:ℝ)*m26 + (-472:ℝ)*m27 + (152:ℝ)*m28 + (152:ℝ)*m29 + (816:ℝ)*m30 + (48:ℝ)*m31 + (192:ℝ)*m32 + (432:ℝ)*m33 + (-96:ℝ)*m34 + (-624:ℝ)*m36 + (-240:ℝ)*m37 + (-288:ℝ)*m41 + (240:ℝ)*m42 + (144:ℝ)*m43 + (-57:ℝ)*m44 + (152:ℝ)*m45 + (96:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (192:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram036
#print axioms Erdos132.NineIntegralGram036.spectrum
