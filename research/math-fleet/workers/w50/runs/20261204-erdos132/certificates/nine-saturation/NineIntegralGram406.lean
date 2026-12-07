import NineGramPencil

namespace Erdos132.NineIntegralGram406
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 406. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9148208906c366a8d52e0508688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 3) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 5) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 0-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 1-v 3)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 4-v 0)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 1-v 4) (v 2+v 2-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 3) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 0-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 0-v 5) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 0-v 3)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 1-v 5) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 1-v 3)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 3) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 0-v 5) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 4-v 0)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 0-v 3) (v 2+v 2-v 2)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 2) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 4-v 3) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 4-v 0)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 2) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 4-v 3) (v 1+v 2-v 3) (v 2+v 0-v 4) (v 2+v 4-v 0) (v 2+v 2-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 3-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 3 2 3 5
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 0-v 1) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 0-v 5) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 0-v 3)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 3 2 3 6
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 1-v 3)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 3 2 3 7
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 0-v 5) (v 2+v 1-v 4) (v 2+v 3-v 0) (v 2+v 0-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 3) (v 0+v 1-v 5) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 1-v 4) (v 2+v 3-v 0) (v 2+v 1-v 3)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 3) (v 0+v 4-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 1-v 4) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 0) (v 0+v 3-v 3) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 2+v 1-v 4) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m29
  simp only [cofactor,zero] at m29
  have m31 := minor real 1 2 3 3 4 5
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 3) (v 0+v 0-v 1) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 0-v 5) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 0-v 3)=0 at m31
  simp only [cofactor,zero] at m31
  have m33 := minor real 1 2 3 3 4 7
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 3) (v 0+v 4-v 2) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 3 3 4 8
  change cofactor (v 0+v 2-v 4) (v 0+v 3-v 3) (v 0+v 2-v 3) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 2-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 2-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m39 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 3+v 0-v 3) (v 3+v 1-v 2) (v 3+v 3-v 8)=0 at m39
  simp only [cofactor,zero] at m39
  have m41 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 3+v 0-v 3) (v 3+v 1-v 2) (v 3+v 2-v 4)=0 at m41
  simp only [cofactor,zero] at m41
  have m44 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 3-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 3+v 0-v 3) (v 3+v 2-v 0) (v 3+v 3-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 3 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 5) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 3) (v 3+v 0-v 3) (v 3+v 2-v 0) (v 3+v 1-v 4)=0 at m45
  simp only [cofactor,zero] at m45
  have m46 := minor real 1 3 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 4-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 3+v 0-v 3) (v 3+v 2-v 0) (v 3+v 4-v 0)=0 at m46
  simp only [cofactor,zero] at m46
  have m47 := minor real 1 3 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 3+v 0-v 3) (v 3+v 2-v 0) (v 3+v 2-v 4)=0 at m47
  simp only [cofactor,zero] at m47
  have m48 := minor real 1 3 8 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 2-v 3) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 2-v 8)=0 at m48
  simp only [cofactor,zero] at m48
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (36:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (-1313:ℝ)*m0 + (260:ℝ)*m1 + (29:ℝ)*m2 + (696:ℝ)*m3 + (-1117:ℝ)*m4 + (1757:ℝ)*m5 + (-1222:ℝ)*m6 + (163:ℝ)*m7 + (-696:ℝ)*m8 + (-174:ℝ)*m9 + (-946:ℝ)*m10 + (211:ℝ)*m11 + (-216:ℝ)*m12 + (1069:ℝ)*m13 + (-1177:ℝ)*m14 + (48:ℝ)*m16 + (652:ℝ)*m17 + (456:ℝ)*m18 + (-10:ℝ)*m19 + (-1327:ℝ)*m20 + (520:ℝ)*m21 + (-177:ℝ)*m22 + (274:ℝ)*m23 + (-296:ℝ)*m24 + (1539:ℝ)*m25 + (206:ℝ)*m26 + (422:ℝ)*m27 + (-711:ℝ)*m28 + (-6:ℝ)*m29 + (324:ℝ)*m31 + (-90:ℝ)*m33 + (-469:ℝ)*m39 + (480:ℝ)*m41 + (27:ℝ)*m44 + (324:ℝ)*m45 + (54:ℝ)*m46 + (-270:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (108:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-5165:ℝ)*m0 + (1031:ℝ)*m1 + (143:ℝ)*m2 + (2628:ℝ)*m3 + (-4267:ℝ)*m4 + (6848:ℝ)*m5 + (-4786:ℝ)*m6 + (595:ℝ)*m7 + (-2628:ℝ)*m8 + (-453:ℝ)*m9 + (-3907:ℝ)*m10 + (769:ℝ)*m11 + (-804:ℝ)*m12 + (4093:ℝ)*m13 + (-4552:ℝ)*m14 + (174:ℝ)*m16 + (2380:ℝ)*m17 + (1716:ℝ)*m18 + (-70:ℝ)*m19 + (-4945:ℝ)*m20 + (2152:ℝ)*m21 + (-591:ℝ)*m22 + (1090:ℝ)*m23 + (-1223:ℝ)*m24 + (5742:ℝ)*m25 + (734:ℝ)*m26 + (1538:ℝ)*m27 + (-2712:ℝ)*m28 + (102:ℝ)*m29 + (1188:ℝ)*m31 + (-333:ℝ)*m33 + (54:ℝ)*m34 + (-1771:ℝ)*m39 + (1824:ℝ)*m41 + (135:ℝ)*m44 + (1188:ℝ)*m45 + (162:ℝ)*m46 + (-1026:ℝ)*m47 + (54:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (108:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (-8924:ℝ)*m0 + (1757:ℝ)*m1 + (284:ℝ)*m2 + (4788:ℝ)*m3 + (-7501:ℝ)*m4 + (11795:ℝ)*m5 + (-8389:ℝ)*m6 + (1156:ℝ)*m7 + (-4788:ℝ)*m8 + (-1056:ℝ)*m9 + (-6547:ℝ)*m10 + (1420:ℝ)*m11 + (-1380:ℝ)*m12 + (7237:ℝ)*m13 + (-7939:ℝ)*m14 + (264:ℝ)*m16 + (4624:ℝ)*m17 + (3084:ℝ)*m18 + (80:ℝ)*m19 + (-9052:ℝ)*m20 + (3712:ℝ)*m21 + (-1176:ℝ)*m22 + (1948:ℝ)*m23 + (-2066:ℝ)*m24 + (10251:ℝ)*m25 + (1460:ℝ)*m26 + (2840:ℝ)*m27 + (-4881:ℝ)*m28 + (-186:ℝ)*m29 + (2160:ℝ)*m31 + (-603:ℝ)*m33 + (54:ℝ)*m34 + (-3322:ℝ)*m39 + (3408:ℝ)*m41 + (216:ℝ)*m44 + (2160:ℝ)*m45 + (324:ℝ)*m46 + (-1836:ℝ)*m47 + (54:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (108:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-668:ℝ)*m0 + (-1:ℝ)*m1 + (-34:ℝ)*m2 + (360:ℝ)*m3 + (-556:ℝ)*m4 + (1055:ℝ)*m5 + (-598:ℝ)*m6 + (124:ℝ)*m7 + (-360:ℝ)*m8 + (-201:ℝ)*m9 + (-385:ℝ)*m10 + (154:ℝ)*m11 + (-120:ℝ)*m12 + (526:ℝ)*m13 + (-499:ℝ)*m14 + (30:ℝ)*m16 + (496:ℝ)*m17 + (240:ℝ)*m18 + (68:ℝ)*m19 + (-874:ℝ)*m20 + (-20:ℝ)*m21 + (-222:ℝ)*m22 + (52:ℝ)*m23 + (-209:ℝ)*m24 + (1395:ℝ)*m25 + (188:ℝ)*m26 + (308:ℝ)*m27 + (-273:ℝ)*m28 + (-312:ℝ)*m29 + (216:ℝ)*m31 + (-63:ℝ)*m33 + (54:ℝ)*m34 + (-256:ℝ)*m39 + (240:ℝ)*m41 + (54:ℝ)*m44 + (216:ℝ)*m45 + (-216:ℝ)*m47 + (54:ℝ)*m48
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (12:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (-407:ℝ)*m0 + (64:ℝ)*m1 + (7:ℝ)*m2 + (218:ℝ)*m3 + (-343:ℝ)*m4 + (565:ℝ)*m5 + (-382:ℝ)*m6 + (67:ℝ)*m7 + (-218:ℝ)*m8 + (-66:ℝ)*m9 + (-298:ℝ)*m10 + (73:ℝ)*m11 + (-58:ℝ)*m12 + (331:ℝ)*m13 + (-343:ℝ)*m14 + (12:ℝ)*m16 + (250:ℝ)*m17 + (144:ℝ)*m18 + (18:ℝ)*m19 + (-457:ℝ)*m20 + (140:ℝ)*m21 + (-81:ℝ)*m22 + (72:ℝ)*m23 + (-104:ℝ)*m24 + (561:ℝ)*m25 + (88:ℝ)*m26 + (146:ℝ)*m27 + (-217:ℝ)*m28 + (-66:ℝ)*m29 + (108:ℝ)*m31 + (-30:ℝ)*m33 + (-159:ℝ)*m39 + (160:ℝ)*m41 + (9:ℝ)*m44 + (108:ℝ)*m45 + (18:ℝ)*m46 + (-90:ℝ)*m47
    by_contra bad
    exact (mul_ne_zero (by norm_num : (12:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram406
#print axioms Erdos132.NineIntegralGram406.spectrum
