import NineGramPencil

namespace Erdos132.NineIntegralGram376
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 376. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb45a69a0d810a4ca6541c90b488 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-4:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 3) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 3-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 1-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 4-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 1-v 5) (v 2+v 4-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 0) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m6
  simp only [cofactor,zero] at m6
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 2-v 5) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 2-v 4) (v 1+v 3-v 1) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 1-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 4-v 5)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 0) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 2-v 4) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 4-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 1+v 1-v 1) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 1-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 3-v 1) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 4-v 5) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 4-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 4) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 4-v 5) (v 1+v 4-v 0) (v 2+v 0-v 3) (v 2+v 4-v 5) (v 2+v 4-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 2-v 0) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 2-v 4) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 3-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 1-v 4)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 5) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 4-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 3) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 2-v 5) (v 1+v 4-v 0) (v 2+v 1-v 5) (v 2+v 2-v 8) (v 2+v 4-v 1)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 0) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 1) (v 2+v 1-v 5) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 0) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 2-v 2) (v 2+v 1-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 0) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 5) (v 2+v 1-v 5) (v 2+v 2-v 2) (v 2+v 4-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 4) (v 0+v 2-v 0) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 0) (v 2+v 1-v 5) (v 2+v 2-v 2) (v 2+v 4-v 1)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 4) (v 0+v 3-v 2) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 1+v 1-v 1) (v 2+v 1-v 5) (v 2+v 3-v 0) (v 2+v 1-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 3 2 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 5) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 4-v 5)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 3 2 6 8
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 5) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 0) (v 2+v 1-v 5) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 3 2 7 8
  change cofactor (v 0+v 1-v 4) (v 0+v 4-v 4) (v 0+v 4-v 1) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 4-v 0) (v 2+v 1-v 5) (v 2+v 4-v 5) (v 2+v 4-v 1)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 0) (v 0+v 3-v 2) (v 1+v 2-v 5) (v 1+v 2-v 4) (v 1+v 3-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 3-v 0)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 3 3 4 6
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 0) (v 0+v 1-v 5) (v 1+v 2-v 5) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 1-v 4)=0 at m35
  simp only [cofactor,zero] at m35
  have m36 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 2-v 0) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 0) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m36
  simp only [cofactor,zero] at m36
  have m37 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 3-v 2) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 3-v 1) (v 2+v 0-v 0) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m37
  simp only [cofactor,zero] at m37
  have m38 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 0) (v 2+v 1-v 4) (v 2+v 1-v 5)=0 at m38
  simp only [cofactor,zero] at m38
  have m39 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 0) (v 2+v 1-v 4) (v 2+v 4-v 1)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 2+v 0-v 0) (v 2+v 1-v 4) (v 2+v 4-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m45 := minor real 1 2 4 2 6 7
  change cofactor (v 0+v 1-v 4) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 4-v 5) (v 2+v 1-v 4) (v 2+v 1-v 5) (v 2+v 4-v 1)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 2 6 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 1-v 5) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 2 6 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 4) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 4-v 0)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 2 6 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 4) (v 0+v 4-v 1) (v 1+v 0-v 4) (v 1+v 1-v 8) (v 1+v 4-v 0) (v 1+v 0-v 5) (v 1+v 1-v 1) (v 1+v 4-v 5)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-4:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (169344:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (2081522:ℝ)*m0 + (-1283172:ℝ)*m1 + (512046:ℝ)*m2 + (562582:ℝ)*m3 + (-225022:ℝ)*m4 + (-2201398:ℝ)*m5 + (611875:ℝ)*m6 + (1956893:ℝ)*m8 + (1995517:ℝ)*m9 + (-1525162:ℝ)*m10 + (926909:ℝ)*m11 + (-3252397:ℝ)*m12 + (-2729652:ℝ)*m13 + (2761236:ℝ)*m14 + (-1213255:ℝ)*m15 + (170387:ℝ)*m16 + (14876:ℝ)*m17 + (512739:ℝ)*m18 + (1342014:ℝ)*m19 + (2496980:ℝ)*m20 + (-1835136:ℝ)*m21 + (611875:ℝ)*m22 + (-516762:ℝ)*m23 + (-52227:ℝ)*m24 + (523225:ℝ)*m25 + (-2265554:ℝ)*m26 + (690185:ℝ)*m27 + (245915:ℝ)*m28 + (-1901485:ℝ)*m29 + (884506:ℝ)*m30 + (-516762:ℝ)*m31 + (-427725:ℝ)*m32 + (-1029159:ℝ)*m33 + (726770:ℝ)*m34 + (-430418:ℝ)*m35 + (-37632:ℝ)*m36 + (-1382976:ℝ)*m37 + (301056:ℝ)*m38 + (-75264:ℝ)*m39 + (-75264:ℝ)*m40 + (-592704:ℝ)*m45 + (-169344:ℝ)*m46 + (254016:ℝ)*m47 + (254016:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (169344:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (169344:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (2640214:ℝ)*m0 + (-1709004:ℝ)*m1 + (686106:ℝ)*m2 + (728114:ℝ)*m3 + (-216650:ℝ)*m4 + (-2874194:ℝ)*m5 + (785201:ℝ)*m6 + (2436271:ℝ)*m8 + (2534639:ℝ)*m9 + (-1946990:ℝ)*m10 + (1175215:ℝ)*m11 + (-4080431:ℝ)*m12 + (-3480060:ℝ)*m13 + (3510972:ℝ)*m14 + (-1552829:ℝ)*m15 + (196609:ℝ)*m16 + (47668:ℝ)*m17 + (596961:ℝ)*m18 + (1648650:ℝ)*m19 + (3189628:ℝ)*m20 + (-2341440:ℝ)*m21 + (785201:ℝ)*m22 + (-674910:ℝ)*m23 + (-78561:ℝ)*m24 + (778163:ℝ)*m25 + (-2843686:ℝ)*m26 + (830755:ℝ)*m27 + (211369:ℝ)*m28 + (-2454575:ℝ)*m29 + (1132670:ℝ)*m30 + (-674910:ℝ)*m31 + (-591471:ℝ)*m32 + (-1520397:ℝ)*m33 + (883270:ℝ)*m34 + (-502246:ℝ)*m35 + (-18816:ℝ)*m36 + (-1834560:ℝ)*m37 + (319872:ℝ)*m38 + (-37632:ℝ)*m39 + (-37632:ℝ)*m40 + (-762048:ℝ)*m45 + (-254016:ℝ)*m46 + (254016:ℝ)*m47 + (254016:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (169344:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (169344:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (1671662:ℝ)*m0 + (-917916:ℝ)*m1 + (342162:ℝ)*m2 + (875242:ℝ)*m3 + (230846:ℝ)*m4 + (-2040586:ℝ)*m5 + (510301:ℝ)*m6 + (1686947:ℝ)*m8 + (1563139:ℝ)*m9 + (-1269526:ℝ)*m10 + (852227:ℝ)*m11 + (-2921971:ℝ)*m12 + (-2068044:ℝ)*m13 + (2256876:ℝ)*m14 + (-1081657:ℝ)*m15 + (-28819:ℝ)*m16 + (91556:ℝ)*m17 + (702333:ℝ)*m18 + (1048578:ℝ)*m19 + (2134316:ℝ)*m20 + (-1743552:ℝ)*m21 + (510301:ℝ)*m22 + (-512550:ℝ)*m23 + (-179613:ℝ)*m24 + (622855:ℝ)*m25 + (-2060462:ℝ)*m26 + (616151:ℝ)*m27 + (92933:ℝ)*m28 + (-1666099:ℝ)*m29 + (653926:ℝ)*m30 + (-512550:ℝ)*m31 + (-510291:ℝ)*m32 + (-1276857:ℝ)*m33 + (697934:ℝ)*m34 + (-316910:ℝ)*m35 + (-37632:ℝ)*m36 + (-1213632:ℝ)*m37 + (131712:ℝ)*m38 + (-75264:ℝ)*m39 + (-75264:ℝ)*m40 + (-762048:ℝ)*m45 + (-254016:ℝ)*m46 + (254016:ℝ)*m47 + (254016:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (169344:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-7:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (12096:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (266890:ℝ)*m0 + (-169716:ℝ)*m1 + (61542:ℝ)*m2 + (114446:ℝ)*m3 + (15274:ℝ)*m4 + (-311918:ℝ)*m5 + (83999:ℝ)*m6 + (248833:ℝ)*m8 + (248321:ℝ)*m9 + (-192914:ℝ)*m10 + (125953:ℝ)*m11 + (-432737:ℝ)*m12 + (-325956:ℝ)*m13 + (340740:ℝ)*m14 + (-156755:ℝ)*m15 + (7567:ℝ)*m16 + (8908:ℝ)*m17 + (89199:ℝ)*m18 + (161526:ℝ)*m19 + (328900:ℝ)*m20 + (-258336:ℝ)*m21 + (83999:ℝ)*m22 + (-93762:ℝ)*m23 + (-25263:ℝ)*m24 + (93917:ℝ)*m25 + (-310522:ℝ)*m26 + (105997:ℝ)*m27 + (3751:ℝ)*m28 + (-245153:ℝ)*m29 + (100898:ℝ)*m30 + (-93762:ℝ)*m31 + (-77121:ℝ)*m32 + (-195075:ℝ)*m33 + (100570:ℝ)*m34 + (-52186:ℝ)*m35 + (-2688:ℝ)*m36 + (-189504:ℝ)*m37 + (21504:ℝ)*m38 + (-5376:ℝ)*m39 + (-5376:ℝ)*m40 + (-96768:ℝ)*m45 + (-30240:ℝ)*m46 + (36288:ℝ)*m47 + (36288:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12096:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (3:ℝ)*v 5) = 0 := by
    have vanishes : (42336:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (-4642:ℝ)*m0 + (21036:ℝ)*m1 + (13302:ℝ)*m2 + (-34730:ℝ)*m3 + (-67270:ℝ)*m4 + (27578:ℝ)*m5 + (-17513:ℝ)*m6 + (32945:ℝ)*m8 + (-26855:ℝ)*m9 + (6350:ℝ)*m10 + (-14023:ℝ)*m11 + (14459:ℝ)*m12 + (13980:ℝ)*m13 + (-5076:ℝ)*m14 + (13157:ℝ)*m15 + (3815:ℝ)*m16 + (1340:ℝ)*m17 + (21555:ℝ)*m18 + (-12090:ℝ)*m19 + (-16756:ℝ)*m20 + (52704:ℝ)*m21 + (-17513:ℝ)*m22 + (-11322:ℝ)*m23 + (40005:ℝ)*m24 + (-24407:ℝ)*m25 + (52054:ℝ)*m26 + (1649:ℝ)*m27 + (-9757:ℝ)*m28 + (15371:ℝ)*m29 + (-11102:ℝ)*m30 + (-11322:ℝ)*m31 + (15507:ℝ)*m32 + (46521:ℝ)*m33 + (-20518:ℝ)*m34 + (-650:ℝ)*m35 + (4704:ℝ)*m36 + (14112:ℝ)*m37 + (-37632:ℝ)*m38 + (9408:ℝ)*m39 + (9408:ℝ)*m40 + (42336:ℝ)*m45 + (21168:ℝ)*m46
    by_contra bad
    exact (mul_ne_zero (by norm_num : (42336:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram376
#print axioms Erdos132.NineIntegralGram376.spectrum
