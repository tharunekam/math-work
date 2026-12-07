import NineGramPencil

namespace Erdos132.NineIntegralGram118
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 118. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x864a2172c8052216032d4163440 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (7:ℝ)*v 1) = 0 ∧
    ((-13:ℝ)*v 0 + (7:ℝ)*v 2) = 0 ∧
    ((-9:ℝ)*v 0 + (7:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (7:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 2-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 3-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 4-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 4-v 0) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 4-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 5-v 0) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 5-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 0-v 5) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 0-v 5)=0 at m5
  simp only [cofactor,zero] at m5
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 4-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 0) (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 4)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 1-v 3) (v 0+v 0-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 5)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 4-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 4-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 5-v 0) (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 5-v 4)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 2-v 1) (v 0+v 0-v 5) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 0+v 0-v 4) (v 0+v 3-v 4) (v 0+v 4-v 0) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 4-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 5-v 0) (v 0+v 0-v 4) (v 0+v 3-v 4) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 5-v 4)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 3-v 4) (v 0+v 0-v 5) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 0-v 5)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 5-v 0) (v 0+v 0-v 4) (v 0+v 4-v 0) (v 0+v 5-v 1) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 5-v 4)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 0-v 0) (v 0+v 0-v 4) (v 0+v 4-v 0) (v 0+v 0-v 5) (v 1+v 0-v 2) (v 1+v 4-v 4) (v 1+v 0-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 3-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 4-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 4-v 4)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 5-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 5-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 5-v 4)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 0-v 4) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 5)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 3-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 4-v 0) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 4-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 5-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 5-v 1) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 5-v 4)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 0-v 4) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 5) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 0-v 5)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 0) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 4-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 5-v 0) (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 5-v 1) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 5-v 4)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 5) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 0-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 0-v 4) (v 0+v 4-v 3) (v 0+v 5-v 0) (v 0+v 0-v 8) (v 0+v 4-v 0) (v 0+v 5-v 1) (v 1+v 0-v 3) (v 1+v 4-v 4) (v 1+v 5-v 4)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 0-v 4) (v 0+v 4-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 4-v 0) (v 0+v 0-v 5) (v 1+v 0-v 3) (v 1+v 4-v 4) (v 1+v 0-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m36 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 3-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 4-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 4-v 4)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 5-v 0) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 5-v 4)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 3) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 0+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 5)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 3 3 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 4-v 3) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 4-v 0) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 4-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 3 3 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 5-v 0) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 5-v 4)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 3 3 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 0+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 5)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 2 3 3 6 7
  change cofactor (v 0+v 1-v 2) (v 0+v 4-v 3) (v 0+v 5-v 0) (v 0+v 1-v 3) (v 0+v 4-v 0) (v 0+v 5-v 1) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 1+v 5-v 4)=0 at m43
  simp only [cofactor,zero] at m43
  have m45 := minor real 1 2 3 4 5 7
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 1) (v 0+v 5-v 0) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 0+v 5-v 1) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 1+v 5-v 4)=0 at m45
  unfold cofactor at m45
  have m47 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 4-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 4-v 0) (v 2+v 0-v 3) (v 2+v 0-v 1) (v 2+v 4-v 3)=0 at m47
  simp only [cofactor,zero] at m47
  have m49 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 3-v 1) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 3-v 4) (v 3+v 0-v 1) (v 3+v 0-v 4) (v 3+v 3-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have m50 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 4) (v 0+v 4-v 3) (v 0+v 0-v 4) (v 0+v 0-v 8) (v 0+v 4-v 0) (v 4+v 0-v 3) (v 4+v 0-v 0) (v 4+v 4-v 8)=0 at m50
  simp only [cofactor,zero] at m50
  have c1 : ((-4:ℝ)*v 0 + (7:ℝ)*v 1) = 0 := by
    have vanishes : (35568:ℝ)*(((-4:ℝ)*v 0 + (7:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (-45546:ℝ)*m0 + (-14780:ℝ)*m1 + (50566:ℝ)*m2 + (100163:ℝ)*m3 + (38392:ℝ)*m4 + (-52987:ℝ)*m5 + (26581:ℝ)*m7 + (2927:ℝ)*m8 + (-40820:ℝ)*m9 + (-16640:ℝ)*m10 + (-20351:ℝ)*m11 + (-21779:ℝ)*m12 + (468:ℝ)*m13 + (24180:ℝ)*m14 + (46927:ℝ)*m15 + (56058:ℝ)*m16 + (-3048:ℝ)*m17 + (104097:ℝ)*m18 + (64130:ℝ)*m19 + (-48360:ℝ)*m21 + (56684:ℝ)*m22 + (47145:ℝ)*m23 + (32190:ℝ)*m24 + (-36997:ℝ)*m25 + (103810:ℝ)*m26 + (72075:ℝ)*m27 + (-87048:ℝ)*m28 + (-95316:ℝ)*m29 + (-10776:ℝ)*m30 + (121462:ℝ)*m31 + (36284:ℝ)*m32 + (27111:ℝ)*m33 + (-6655:ℝ)*m34 + (7498:ℝ)*m36 + (57963:ℝ)*m37 + (8320:ℝ)*m38 + (27898:ℝ)*m39 + (-49189:ℝ)*m40 + (-33745:ℝ)*m41 + (16517:ℝ)*m42 + (49189:ℝ)*m43 + (-15444:ℝ)*m45 + (-17784:ℝ)*m47 + (62244:ℝ)*m49 + (-35568:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (35568:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-13:ℝ)*v 0 + (7:ℝ)*v 2) = 0 := by
    have vanishes : (11856:ℝ)*(((-13:ℝ)*v 0 + (7:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (47451:ℝ)*m0 + (28520:ℝ)*m1 + (-35365:ℝ)*m2 + (1603:ℝ)*m3 + (-49432:ℝ)*m4 + (-13925:ℝ)*m5 + (27854:ℝ)*m7 + (-12302:ℝ)*m8 + (10712:ℝ)*m9 + (-8320:ℝ)*m10 + (-31123:ℝ)*m11 + (76292:ℝ)*m12 + (-30888:ℝ)*m13 + (-19032:ℝ)*m14 + (-97234:ℝ)*m15 + (11670:ℝ)*m16 + (68301:ℝ)*m17 + (5565:ℝ)*m18 + (36853:ℝ)*m19 + (48438:ℝ)*m21 + (-19937:ℝ)*m22 + (-80367:ℝ)*m23 + (10110:ℝ)*m24 + (9631:ℝ)*m25 + (39536:ℝ)*m26 + (-55932:ℝ)*m27 + (18720:ℝ)*m28 + (-16536:ℝ)*m29 + (82392:ℝ)*m30 + (-54580:ℝ)*m31 + (7369:ℝ)*m32 + (-58863:ℝ)*m33 + (-1133:ℝ)*m34 + (-52111:ℝ)*m36 + (-13512:ℝ)*m37 + (4160:ℝ)*m38 + (-1612:ℝ)*m39 + (2737:ℝ)*m40 + (-20663:ℝ)*m41 + (-28250:ℝ)*m42 + (-2737:ℝ)*m43 + (23400:ℝ)*m45 + (11856:ℝ)*m47 + (-20748:ℝ)*m49 + (-17784:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (11856:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-9:ℝ)*v 0 + (7:ℝ)*v 3) = 0 := by
    have vanishes : (17784:ℝ)*(((-9:ℝ)*v 0 + (7:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (-135528:ℝ)*m0 + (44752:ℝ)*m1 + (31384:ℝ)*m2 + (115493:ℝ)*m3 + (159034:ℝ)*m4 + (-39943:ℝ)*m5 + (53029:ℝ)*m7 + (-141727:ℝ)*m8 + (-20852:ℝ)*m9 + (8944:ℝ)*m10 + (91003:ℝ)*m11 + (-162173:ℝ)*m12 + (23868:ℝ)*m13 + (29796:ℝ)*m14 + (346939:ℝ)*m15 + (-39378:ℝ)*m16 + (-122730:ℝ)*m17 + (120351:ℝ)*m18 + (-11278:ℝ)*m19 + (-215202:ℝ)*m21 + (126878:ℝ)*m22 + (320817:ℝ)*m23 + (-11766:ℝ)*m24 + (-54373:ℝ)*m25 + (-25424:ℝ)*m26 + (2631:ℝ)*m27 + (-82368:ℝ)*m28 + (-47580:ℝ)*m29 + (-204042:ℝ)*m30 + (225256:ℝ)*m31 + (188:ℝ)*m32 + (115437:ℝ)*m33 + (-42283:ℝ)*m34 + (47770:ℝ)*m36 + (111243:ℝ)*m37 + (-4472:ℝ)*m38 + (18850:ℝ)*m39 + (-109585:ℝ)*m40 + (-68869:ℝ)*m41 + (48623:ℝ)*m42 + (109585:ℝ)*m43 + (-40716:ℝ)*m45 + (-35568:ℝ)*m47 + (-8892:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (17784:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (7:ℝ)*v 4) = 0 := by
    have vanishes : (936:ℝ)*(((-1:ℝ)*v 0 + (7:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (-474:ℝ)*m0 + (740:ℝ)*m1 + (1226:ℝ)*m2 + (-791:ℝ)*m3 + (-16:ℝ)*m4 + (415:ℝ)*m5 + (-841:ℝ)*m7 + (-1523:ℝ)*m8 + (572:ℝ)*m9 + (1040:ℝ)*m10 + (71:ℝ)*m11 + (-1777:ℝ)*m12 + (1404:ℝ)*m13 + (468:ℝ)*m14 + (-283:ℝ)*m15 + (-834:ℝ)*m16 + (1020:ℝ)*m17 + (-2541:ℝ)*m18 + (-2042:ℝ)*m19 + (-936:ℝ)*m21 + (568:ℝ)*m22 + (1995:ℝ)*m23 + (-366:ℝ)*m24 + (-755:ℝ)*m25 + (-1162:ℝ)*m26 + (933:ℝ)*m27 + (-2340:ℝ)*m28 + (-936:ℝ)*m29 + (-1080:ℝ)*m30 + (218:ℝ)*m31 + (-404:ℝ)*m32 + (2373:ℝ)*m33 + (1819:ℝ)*m34 + (458:ℝ)*m36 + (-243:ℝ)*m37 + (572:ℝ)*m38 + (338:ℝ)*m39 + (49:ℝ)*m40 + (517:ℝ)*m41 + (-1073:ℝ)*m42 + (-49:ℝ)*m43 + (-468:ℝ)*m45 + (-936:ℝ)*m47 + (1404:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (936:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
    have vanishes : (320112:ℝ)*(((-3:ℝ)*v 0 + (7:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (553533:ℝ)*m0 + (-511484:ℝ)*m1 + (169789:ℝ)*m2 + (-228256:ℝ)*m3 + (-455036:ℝ)*m4 + (-227590:ℝ)*m5 + (-83087:ℝ)*m7 + (359231:ℝ)*m8 + (268372:ℝ)*m9 + (240760:ℝ)*m10 + (-22340:ℝ)*m11 + (750187:ℝ)*m12 + (185796:ℝ)*m13 + (-27612:ℝ)*m14 + (-1857833:ℝ)*m15 + (673116:ℝ)*m16 + (1421349:ℝ)*m17 + (-1120308:ℝ)*m18 + (-352897:ℝ)*m19 + (833274:ℝ)*m21 + (-571021:ℝ)*m22 + (-1485204:ℝ)*m23 + (409632:ℝ)*m24 + (476984:ℝ)*m25 + (894418:ℝ)*m26 + (644673:ℝ)*m27 + (298584:ℝ)*m28 + (-452556:ℝ)*m29 + (1555308:ℝ)*m30 + (-839030:ℝ)*m31 + (-328327:ℝ)*m32 + (-63798:ℝ)*m33 + (986870:ℝ)*m34 + (-461477:ℝ)*m36 + (-228843:ℝ)*m37 + (-141128:ℝ)*m38 + (79066:ℝ)*m39 + (280322:ℝ)*m40 + (436166:ℝ)*m41 + (-536971:ℝ)*m42 + (-280322:ℝ)*m43 + (-155844:ℝ)*m45 + (160056:ℝ)*m47 + (320112:ℝ)*m50
    by_contra bad
    exact (mul_ne_zero (by norm_num : (320112:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram118
#print axioms Erdos132.NineIntegralGram118.spectrum
