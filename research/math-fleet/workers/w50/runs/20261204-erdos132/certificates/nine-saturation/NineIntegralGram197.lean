import NineGramPencil

namespace Erdos132.NineIntegralGram197
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 197. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x611ad96db8820582a30420c8448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (1:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (1:ℝ)*v 4) = 0 ∧
    ((-13:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz1 : v 1 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 2) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 2-v 0)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 0-v 2)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 1-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 3-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 1+v 0-v 3)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 2-v 0) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 2)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 1-v 1) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 0-v 2) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 0-v 3)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 0-v 2)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 1-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 0) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 3-v 3)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 2) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 1+v 0-v 3)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 3-v 0) (v 1+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 3)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 0-v 2) (v 1+v 0-v 2) (v 1+v 0-v 3) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 0-v 2) (v 1+v 0-v 3)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 1+v 0-v 0) (v 1+v 1-v 4) (v 1+v 3-v 3)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 2) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 1-v 4) (v 1+v 0-v 3)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 4) (v 0+v 0-v 2) (v 1+v 0-v 2) (v 1+v 3-v 0) (v 1+v 0-v 2) (v 1+v 0-v 0) (v 1+v 3-v 3) (v 1+v 0-v 3)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 2) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 1+v 1-v 1) (v 1+v 1-v 1) (v 1+v 0-v 2) (v 1+v 1-v 4)=0 at m21
  simp only [cofactor,zero] at m21
  have m26 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 0-v 8)=0 at m26
  simp only [cofactor,zero] at m26
  have m28 := minor real 1 2 5 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 2) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 3-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m34 := minor real 1 2 5 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 1+v 3-v 0) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 0+v 3-v 5)=0 at m34
  simp only [cofactor,zero] at m34
  have m39 := minor real 1 3 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 4) (v 1+v 3-v 3) (v 2+v 0-v 1) (v 2+v 1-v 3) (v 2+v 3-v 1)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 3 5 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 0+v 3-v 5)=0 at m40
  simp only [cofactor,zero] at m40
  have m43 := minor real 1 3 6 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 1-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 1-v 4) (v 1+v 0-v 3) (v 1+v 1-v 4) (v 1+v 1-v 8)=0 at m43
  simp only [cofactor,zero] at m43
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (36:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 1) = 0 := by
      linear_combination (39:ℝ)*m0 + (-16:ℝ)*m1 + (8:ℝ)*m2 + (-18:ℝ)*m3 + (12:ℝ)*m4 + (24:ℝ)*m5 + (-40:ℝ)*m6 + (66:ℝ)*m7 + (18:ℝ)*m8 + (12:ℝ)*m9 + (38:ℝ)*m10 + (-6:ℝ)*m11 + (-18:ℝ)*m12 + (-30:ℝ)*m14 + (18:ℝ)*m15 + (-18:ℝ)*m16 + (-18:ℝ)*m18 + (18:ℝ)*m19 + (18:ℝ)*m20 + (18:ℝ)*m21 + (-18:ℝ)*m26 + (18:ℝ)*m39 + (-18:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (36:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 2)*v 0*v 1) = 0 := by
      linear_combination (54:ℝ)*m0 + (-53:ℝ)*m1 + (1:ℝ)*m2 + (-27:ℝ)*m3 + (33:ℝ)*m4 + (45:ℝ)*m5 + (-71:ℝ)*m6 + (114:ℝ)*m7 + (18:ℝ)*m8 + (24:ℝ)*m9 + (22:ℝ)*m10 + (-18:ℝ)*m11 + (-36:ℝ)*m12 + (-9:ℝ)*m13 + (-54:ℝ)*m14 + (36:ℝ)*m15 + (-36:ℝ)*m16 + (18:ℝ)*m17 + (-36:ℝ)*m18 + (36:ℝ)*m19 + (36:ℝ)*m20 + (36:ℝ)*m21 + (-18:ℝ)*m26 + (36:ℝ)*m39 + (-36:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (36:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (1:ℝ)*v 3) = 0 := by
    have vanishes : (108:ℝ)*(((-7:ℝ)*v 0 + (1:ℝ)*v 3)*v 0*v 1) = 0 := by
      linear_combination (233:ℝ)*m0 + (-247:ℝ)*m1 + (-17:ℝ)*m2 + (-117:ℝ)*m3 + (153:ℝ)*m4 + (203:ℝ)*m5 + (-317:ℝ)*m6 + (540:ℝ)*m7 + (72:ℝ)*m8 + (108:ℝ)*m9 + (72:ℝ)*m10 + (-62:ℝ)*m11 + (-162:ℝ)*m12 + (-45:ℝ)*m13 + (-238:ℝ)*m14 + (162:ℝ)*m15 + (-162:ℝ)*m16 + (54:ℝ)*m17 + (-162:ℝ)*m18 + (162:ℝ)*m19 + (162:ℝ)*m20 + (162:ℝ)*m21 + (-108:ℝ)*m26 + (162:ℝ)*m39 + (-162:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (1:ℝ)*v 4) = 0 := by
    have vanishes : (108:ℝ)*(((-9:ℝ)*v 0 + (1:ℝ)*v 4)*v 0*v 1) = 0 := by
      linear_combination (305:ℝ)*m0 + (-319:ℝ)*m1 + (-17:ℝ)*m2 + (-171:ℝ)*m3 + (207:ℝ)*m4 + (275:ℝ)*m5 + (-371:ℝ)*m6 + (648:ℝ)*m7 + (72:ℝ)*m8 + (108:ℝ)*m9 + (90:ℝ)*m10 + (-80:ℝ)*m11 + (-216:ℝ)*m12 + (-45:ℝ)*m13 + (-328:ℝ)*m14 + (216:ℝ)*m15 + (-216:ℝ)*m16 + (54:ℝ)*m17 + (-216:ℝ)*m18 + (216:ℝ)*m19 + (216:ℝ)*m20 + (216:ℝ)*m21 + (-162:ℝ)*m26 + (216:ℝ)*m39 + (-216:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  have c5 : ((-13:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (1296:ℝ)*(((-13:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 1) = 0 := by
      linear_combination (5065:ℝ)*m0 + (-6254:ℝ)*m1 + (-1078:ℝ)*m2 + (-2934:ℝ)*m3 + (3816:ℝ)*m4 + (5230:ℝ)*m5 + (-7006:ℝ)*m6 + (11772:ℝ)*m7 + (1332:ℝ)*m8 + (2376:ℝ)*m9 + (-234:ℝ)*m10 + (-1384:ℝ)*m11 + (-3834:ℝ)*m12 + (-1116:ℝ)*m13 + (-5480:ℝ)*m14 + (3888:ℝ)*m15 + (-4104:ℝ)*m16 + (1080:ℝ)*m17 + (-3888:ℝ)*m18 + (3672:ℝ)*m19 + (3672:ℝ)*m20 + (3672:ℝ)*m21 + (-2592:ℝ)*m26 + (216:ℝ)*m28 + (216:ℝ)*m34 + (3888:ℝ)*m39 + (-432:ℝ)*m40 + (-3888:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1296:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz1)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram197
#print axioms Erdos132.NineIntegralGram197.spectrum
