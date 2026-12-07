import NineGramPencil

namespace Erdos132.NineIntegralGram293
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 293. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x65b35bb6b70bb1912b80ab23088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 0 + (9:ℝ)*v 3) = 0 ∧
    ((-7:ℝ)*v 0 + (9:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 0-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 4-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 5-v 5)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 0-v 1) (v 2+v 4-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 4-v 5) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 4-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m8 := minor real 1 2 3 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 5) (v 2+v 1-v 0) (v 2+v 3-v 4) (v 2+v 4-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m10 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 1) (v 0+v 0-v 0) (v 0+v 1-v 1) (v 0+v 0-v 8)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 0+v 0-v 0) (v 0+v 1-v 1) (v 0+v 3-v 5)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 0+v 0-v 0) (v 0+v 1-v 1) (v 0+v 4-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 1) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 0-v 8)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 3) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 3-v 5)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 3-v 3) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 4-v 4) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 0+v 4-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m18 := minor real 1 2 4 2 3 4
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 1) (v 0+v 1-v 1) (v 0+v 2-v 1) (v 0+v 0-v 8)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 4 2 5 7
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 4-v 5) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 4-v 5) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 0+v 4-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 4 2 5 8
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 4) (v 0+v 5-v 4) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 1+v 5-v 3) (v 0+v 1-v 1) (v 0+v 3-v 5) (v 0+v 5-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m22 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 3+v 0-v 4) (v 3+v 1-v 3) (v 3+v 3-v 8)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 5 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 4) (v 3+v 0-v 4) (v 3+v 1-v 3) (v 3+v 4-v 5)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 5 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 4-v 5) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 4-v 5) (v 3+v 0-v 4) (v 3+v 1-v 3) (v 3+v 4-v 1)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 5 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 5-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 5-v 3) (v 3+v 0-v 4) (v 3+v 1-v 3) (v 3+v 5-v 3)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 3) (v 3+v 0-v 4) (v 3+v 2-v 4) (v 3+v 3-v 8)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 1) (v 1+v 3-v 3) (v 3+v 0-v 4) (v 3+v 0-v 5) (v 3+v 3-v 8)=0 at m27
  simp only [cofactor,zero] at m27
  have c1 : ((-1:ℝ)*v 0 + (3:ℝ)*v 1) = 0 := by
    have vanishes : (96:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (9:ℝ)*m0 + (48:ℝ)*m1 + (-12:ℝ)*m2 + (-36:ℝ)*m3 + (-36:ℝ)*m4 + (-48:ℝ)*m8 + (32:ℝ)*m10 + (-144:ℝ)*m11 + (8:ℝ)*m13 + (-8:ℝ)*m18 + (48:ℝ)*m22 + (96:ℝ)*m23 + (-96:ℝ)*m24
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (96:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (9:ℝ)*m0 + (48:ℝ)*m1 + (-12:ℝ)*m2 + (-36:ℝ)*m3 + (-36:ℝ)*m4 + (-48:ℝ)*m8 + (-64:ℝ)*m10 + (-144:ℝ)*m11 + (56:ℝ)*m13 + (-56:ℝ)*m18 + (48:ℝ)*m22 + (96:ℝ)*m23 + (-96:ℝ)*m24
    by_contra bad
    exact (mul_ne_zero (by norm_num : (96:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-1:ℝ)*v 0 + (9:ℝ)*v 3) = 0 := by
    have vanishes : (384:ℝ)*(((-1:ℝ)*v 0 + (9:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (243:ℝ)*m0 + (-240:ℝ)*m1 + (-2244:ℝ)*m2 + (1620:ℝ)*m3 + (-108:ℝ)*m4 + (-864:ℝ)*m5 + (-4320:ℝ)*m6 + (2400:ℝ)*m8 + (-208:ℝ)*m10 + (-648:ℝ)*m11 + (864:ℝ)*m12 + (-232:ℝ)*m13 + (-648:ℝ)*m14 + (-864:ℝ)*m15 + (-432:ℝ)*m16 + (232:ℝ)*m18 + (-864:ℝ)*m19 + (-864:ℝ)*m20 + (1128:ℝ)*m22 + (672:ℝ)*m23 + (480:ℝ)*m24 + (-3456:ℝ)*m25 + (216:ℝ)*m26 + (864:ℝ)*m27
    by_contra bad
    exact (mul_ne_zero (by norm_num : (384:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-7:ℝ)*v 0 + (9:ℝ)*v 4) = 0 := by
    have vanishes : (384:ℝ)*(((-7:ℝ)*v 0 + (9:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (675:ℝ)*m0 + (912:ℝ)*m1 + (60:ℝ)*m2 + (-2700:ℝ)*m3 + (-972:ℝ)*m4 + (864:ℝ)*m5 + (2592:ℝ)*m6 + (-2208:ℝ)*m8 + (1136:ℝ)*m10 + (-2376:ℝ)*m11 + (-2592:ℝ)*m12 + (-328:ℝ)*m13 + (-648:ℝ)*m14 + (-864:ℝ)*m15 + (-432:ℝ)*m16 + (328:ℝ)*m18 + (-864:ℝ)*m19 + (-864:ℝ)*m20 + (-1176:ℝ)*m22 + (2976:ℝ)*m23 + (-1824:ℝ)*m24 + (3456:ℝ)*m25 + (216:ℝ)*m26 + (864:ℝ)*m27
    by_contra bad
    exact (mul_ne_zero (by norm_num : (384:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (9:ℝ)*v 5) = 0 := by
    have vanishes : (384:ℝ)*(((-4:ℝ)*v 0 + (9:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (675:ℝ)*m0 + (336:ℝ)*m1 + (-1092:ℝ)*m2 + (-972:ℝ)*m3 + (-972:ℝ)*m4 + (864:ℝ)*m5 + (-864:ℝ)*m6 + (96:ℝ)*m8 + (752:ℝ)*m10 + (-2376:ℝ)*m11 + (-864:ℝ)*m12 + (-424:ℝ)*m13 + (-648:ℝ)*m14 + (-864:ℝ)*m15 + (-432:ℝ)*m16 + (424:ℝ)*m18 + (-864:ℝ)*m19 + (-864:ℝ)*m20 + (-24:ℝ)*m22 + (1824:ℝ)*m23 + (-672:ℝ)*m24 + (216:ℝ)*m26 + (864:ℝ)*m27
    by_contra bad
    exact (mul_ne_zero (by norm_num : (384:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram293
#print axioms Erdos132.NineIntegralGram293.spectrum
