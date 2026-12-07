import NineGramPencil

namespace Erdos132.NineIntegralGram262
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 262. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa8da2d30aa09110a0d423281088 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (7:ℝ)*v 1) = 0 ∧
    ((-4:ℝ)*v 0 + (7:ℝ)*v 2) = 0 ∧
    ((-12:ℝ)*v 0 + (7:ℝ)*v 3) = 0 ∧
    ((-9:ℝ)*v 0 + (7:ℝ)*v 4) = 0 ∧
    ((-3:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 1) (j := 2) (by decide))
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 0-v 1)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 1-v 0)=0 at m2
  simp only [cofactor,zero] at m2
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 2-v 2)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 1-v 5) (v 2+v 1-v 1)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 0-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 0-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 1-v 2) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 0)=0 at m7
  simp only [cofactor,zero] at m7
  have m9 := minor real 1 2 3 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 2-v 8) (v 2+v 1-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 1-v 2) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 1-v 0)=0 at m11
  simp only [cofactor,zero] at m11
  have m12 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 0-v 5) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 0-v 4) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 0-v 5)=0 at m12
  simp only [cofactor,zero] at m12
  have m13 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 2-v 2)=0 at m13
  simp only [cofactor,zero] at m13
  have m14 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 0-v 1) (v 2+v 1-v 1)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 5) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 0-v 4) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 0-v 5)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 2-v 2)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 1-v 2) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 1-v 0) (v 2+v 1-v 1)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 2-v 0) (v 2+v 0-v 4) (v 2+v 0-v 5) (v 2+v 2-v 2)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 5) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 0-v 4) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 0-v 5) (v 2+v 1-v 1)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 2-v 0) (v 1+v 1-v 1) (v 2+v 0-v 4) (v 2+v 2-v 2) (v 2+v 1-v 1)=0 at m20
  simp only [cofactor,zero] at m20
  have m25 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 1+v 1-v 2) (v 2+v 1-v 5) (v 2+v 0-v 1) (v 2+v 1-v 0)=0 at m25
  simp only [cofactor,zero] at m25
  have m27 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 3) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 2+v 1-v 5) (v 2+v 0-v 1) (v 2+v 2-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m32 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 0) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 0-v 8)=0 at m32
  simp only [cofactor,zero] at m32
  have m34 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 3) (v 0+v 0-v 5) (v 1+v 0-v 3) (v 1+v 1-v 8) (v 1+v 0-v 4) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 0+v 0-v 1)=0 at m34
  simp only [cofactor,zero] at m34
  have m36 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 4) (v 0+v 0-v 0) (v 1+v 0-v 3) (v 1+v 2-v 5) (v 1+v 0-v 0) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 0+v 0-v 8)=0 at m36
  simp only [cofactor,zero] at m36
  have m39 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 2) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 1-v 2) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 4)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 0-v 5) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 0-v 4) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 0-v 1)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 2-v 1) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 2-v 0) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 2-v 5)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 1-v 0) (v 1+v 0-v 3) (v 1+v 0-v 0) (v 1+v 1-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 1-v 5)=0 at m42
  simp only [cofactor,zero] at m42
  have c1 : ((-1:ℝ)*v 0 + (7:ℝ)*v 1) = 0 := by
    have vanishes : (45:ℝ)*(((-1:ℝ)*v 0 + (7:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (136:ℝ)*m1 + (-44:ℝ)*m2 + (-104:ℝ)*m4 + (12:ℝ)*m5 + (48:ℝ)*m6 + (4:ℝ)*m7 + (4:ℝ)*m9 + (-116:ℝ)*m10 + (329:ℝ)*m11 + (-108:ℝ)*m12 + (203:ℝ)*m13 + (-1175:ℝ)*m14 + (56:ℝ)*m15 + (102:ℝ)*m16 + (449:ℝ)*m17 + (-56:ℝ)*m18 + (-56:ℝ)*m19 + (467:ℝ)*m20 + (-367:ℝ)*m25 + (-367:ℝ)*m27 + (90:ℝ)*m32 + (-180:ℝ)*m34 + (-45:ℝ)*m36 + (-30:ℝ)*m39 + (45:ℝ)*m40 + (-45:ℝ)*m41 + (-45:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (45:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-4:ℝ)*v 0 + (7:ℝ)*v 2) = 0 := by
    have vanishes : (60:ℝ)*(((-4:ℝ)*v 0 + (7:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (191:ℝ)*m1 + (71:ℝ)*m2 + (-109:ℝ)*m4 + (-153:ℝ)*m5 + (-17:ℝ)*m6 + (54:ℝ)*m7 + (54:ℝ)*m9 + (-271:ℝ)*m10 + (539:ℝ)*m11 + (-128:ℝ)*m12 + (273:ℝ)*m13 + (-2090:ℝ)*m14 + (91:ℝ)*m15 + (257:ℝ)*m16 + (934:ℝ)*m17 + (-91:ℝ)*m18 + (-126:ℝ)*m19 + (1002:ℝ)*m20 + (-632:ℝ)*m25 + (-632:ℝ)*m27 + (60:ℝ)*m32 + (-120:ℝ)*m34 + (-30:ℝ)*m36 + (120:ℝ)*m39 + (30:ℝ)*m40 + (-30:ℝ)*m41 + (-30:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (60:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-12:ℝ)*v 0 + (7:ℝ)*v 3) = 0 := by
    have vanishes : (60:ℝ)*(((-12:ℝ)*v 0 + (7:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (251:ℝ)*m1 + (-109:ℝ)*m2 + (-229:ℝ)*m4 + (87:ℝ)*m5 + (103:ℝ)*m6 + (-6:ℝ)*m7 + (-6:ℝ)*m9 + (-211:ℝ)*m10 + (539:ℝ)*m11 + (-188:ℝ)*m12 + (273:ℝ)*m13 + (-2210:ℝ)*m14 + (91:ℝ)*m15 + (197:ℝ)*m16 + (814:ℝ)*m17 + (-91:ℝ)*m18 + (-126:ℝ)*m19 + (822:ℝ)*m20 + (-692:ℝ)*m25 + (-692:ℝ)*m27 + (-30:ℝ)*m32 + (-360:ℝ)*m34 + (-90:ℝ)*m36 + (-60:ℝ)*m39 + (90:ℝ)*m40 + (-90:ℝ)*m41 + (-90:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (60:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-9:ℝ)*v 0 + (7:ℝ)*v 4) = 0 := by
    have vanishes : (180:ℝ)*(((-9:ℝ)*v 0 + (7:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (-403:ℝ)*m1 + (677:ℝ)*m2 + (197:ℝ)*m4 + (-471:ℝ)*m5 + (-519:ℝ)*m6 + (158:ℝ)*m7 + (158:ℝ)*m9 + (-277:ℝ)*m10 + (133:ℝ)*m11 + (564:ℝ)*m12 + (-329:ℝ)*m13 + (470:ℝ)*m14 + (-203:ℝ)*m15 + (459:ℝ)*m16 + (358:ℝ)*m17 + (203:ℝ)*m18 + (-322:ℝ)*m19 + (334:ℝ)*m20 + (256:ℝ)*m25 + (256:ℝ)*m27 + (-540:ℝ)*m32 + (1080:ℝ)*m34 + (270:ℝ)*m36 + (-240:ℝ)*m39 + (-270:ℝ)*m40 + (270:ℝ)*m41 + (270:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (180:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-3:ℝ)*v 0 + (7:ℝ)*v 5) = 0 := by
    have vanishes : (90:ℝ)*(((-3:ℝ)*v 0 + (7:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (284:ℝ)*m1 + (-166:ℝ)*m2 + (-106:ℝ)*m4 + (-12:ℝ)*m5 + (162:ℝ)*m6 + (-4:ℝ)*m7 + (-4:ℝ)*m9 + (-94:ℝ)*m10 + (406:ℝ)*m11 + (-312:ℝ)*m12 + (427:ℝ)*m13 + (-1135:ℝ)*m14 + (154:ℝ)*m15 + (3:ℝ)*m16 + (391:ℝ)*m17 + (-154:ℝ)*m18 + (56:ℝ)*m19 + (478:ℝ)*m20 + (-368:ℝ)*m25 + (-368:ℝ)*m27 + (225:ℝ)*m32 + (-450:ℝ)*m34 + (-270:ℝ)*m36 + (30:ℝ)*m39 + (270:ℝ)*m40 + (-270:ℝ)*m41 + (-270:ℝ)*m42
    by_contra bad
    exact (mul_ne_zero (by norm_num : (90:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram262
#print axioms Erdos132.NineIntegralGram262.spectrum
