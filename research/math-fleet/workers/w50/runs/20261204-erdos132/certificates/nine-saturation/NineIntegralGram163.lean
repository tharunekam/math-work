import NineGramPencil

namespace Erdos132.NineIntegralGram163
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 163. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x90070461a913894b234c88e3408 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 ∧
    ((-7:ℝ)*v 0 + (3:ℝ)*v 2) = 0 ∧
    ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (3:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz3 : v 3 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 5) (by decide))
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 0+v 0-v 1) (v 0+v 1-v 5) (v 0+v 2-v 2)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 0+v 0-v 1) (v 0+v 1-v 5) (v 0+v 3-v 4)=0 at m2
  simp only [cofactor,zero] at m2
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 3-v 4)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 4-v 4)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 3-v 2)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 0+v 0-v 1) (v 0+v 2-v 2) (v 0+v 4-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 4-v 2) (v 1+v 3-v 4) (v 0+v 0-v 1) (v 0+v 4-v 4) (v 0+v 3-v 2)=0 at m10
  simp only [cofactor,zero] at m10
  have m15 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 4-v 4)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 0+v 1-v 5) (v 0+v 2-v 2) (v 0+v 3-v 2)=0 at m16
  simp only [cofactor,zero] at m16
  have m18 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 2-v 3) (v 0+v 4-v 3) (v 0+v 3-v 4) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 1+v 3-v 4) (v 0+v 2-v 2) (v 0+v 4-v 4) (v 0+v 3-v 2)=0 at m18
  unfold cofactor at m18
  have m19 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 3-v 0)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 4-v 3) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 4-v 3)=0 at m21
  simp only [cofactor,zero] at m21
  have m22 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 0) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 3-v 4)=0 at m22
  simp only [cofactor,zero] at m22
  have m23 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 2-v 3) (v 1+v 0-v 0) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 0-v 2) (v 2+v 2-v 8)=0 at m23
  simp only [cofactor,zero] at m23
  have m24 := minor real 1 2 4 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 1) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 0-v 5) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 0-v 2) (v 2+v 3-v 0)=0 at m24
  simp only [cofactor,zero] at m24
  have m25 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m25
  simp only [cofactor,zero] at m25
  have m26 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 3)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 0) (v 1+v 2-v 4) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 5 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 0-v 0) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 6 7
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 3-v 4) (v 1+v 0-v 0) (v 1+v 4-v 2) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 4-v 3) (v 2+v 3-v 4)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 6 8
  change cofactor (v 0+v 0-v 8) (v 0+v 4-v 3) (v 0+v 4-v 4) (v 1+v 0-v 0) (v 1+v 4-v 2) (v 1+v 4-v 3) (v 2+v 0-v 3) (v 2+v 4-v 3) (v 2+v 4-v 0)=0 at m33
  simp only [cofactor,zero] at m33
  have m36 := minor real 1 2 4 2 4 5
  change cofactor (v 0+v 1-v 0) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 2+v 1-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0)=0 at m36
  simp only [cofactor,zero] at m36
  have m39 := minor real 1 2 4 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 4-v 3) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 4-v 2) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 3)=0 at m39
  simp only [cofactor,zero] at m39
  have m40 := minor real 1 2 4 4 5 7
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 3-v 4) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 3-v 4) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 3-v 4)=0 at m40
  simp only [cofactor,zero] at m40
  have m41 := minor real 1 2 4 4 5 8
  change cofactor (v 0+v 2-v 3) (v 0+v 3-v 2) (v 0+v 4-v 4) (v 1+v 2-v 4) (v 1+v 3-v 2) (v 1+v 4-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 2+v 4-v 0)=0 at m41
  simp only [cofactor,zero] at m41
  have m42 := minor real 1 4 5 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 0) (v 3+v 0-v 2) (v 3+v 2-v 0) (v 3+v 3-v 8)=0 at m42
  simp only [cofactor,zero] at m42
  have m43 := minor real 1 4 5 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 0) (v 3+v 0-v 2) (v 3+v 2-v 0) (v 3+v 4-v 0)=0 at m43
  simp only [cofactor,zero] at m43
  have m44 := minor real 1 4 6 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 3) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 4-v 3) (v 4+v 0-v 3) (v 4+v 2-v 3) (v 4+v 4-v 8)=0 at m44
  simp only [cofactor,zero] at m44
  have c1 : ((-3:ℝ)*v 0 + (1:ℝ)*v 1) = 0 := by
    have vanishes : (216:ℝ)*(((-3:ℝ)*v 0 + (1:ℝ)*v 1)*v 0*v 3) = 0 := by
      linear_combination (360:ℝ)*m6 + (-720:ℝ)*m7 + (-360:ℝ)*m10 + (432:ℝ)*m18 + (412:ℝ)*m19 + (36:ℝ)*m20 + (-272:ℝ)*m21 + (-624:ℝ)*m22 + (-646:ℝ)*m25 + (586:ℝ)*m26 + (504:ℝ)*m27 + (164:ℝ)*m28 + (-8:ℝ)*m29 + (-930:ℝ)*m30 + (-366:ℝ)*m31 + (600:ℝ)*m32 + (368:ℝ)*m33 + (36:ℝ)*m36 + (-162:ℝ)*m39 + (-162:ℝ)*m40 + (54:ℝ)*m41 + (-243:ℝ)*m42 + (324:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (216:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c2 : ((-7:ℝ)*v 0 + (3:ℝ)*v 2) = 0 := by
    have vanishes : (108:ℝ)*(((-7:ℝ)*v 0 + (3:ℝ)*v 2)*v 0*v 3) = 0 := by
      linear_combination (333:ℝ)*m6 + (-774:ℝ)*m7 + (108:ℝ)*m8 + (-441:ℝ)*m10 + (540:ℝ)*m18 + (409:ℝ)*m19 + (36:ℝ)*m20 + (-194:ℝ)*m21 + (-696:ℝ)*m22 + (-886:ℝ)*m25 + (790:ℝ)*m26 + (720:ℝ)*m27 + (194:ℝ)*m28 + (7:ℝ)*m29 + (-1137:ℝ)*m30 + (-402:ℝ)*m31 + (798:ℝ)*m32 + (380:ℝ)*m33 + (36:ℝ)*m36 + (-135:ℝ)*m39 + (-81:ℝ)*m40 + (54:ℝ)*m41 + (-243:ℝ)*m42 + (324:ℝ)*m43 + (54:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c3 : ((-4:ℝ)*v 0 + (3:ℝ)*v 3) = 0 := by
    have vanishes : (216:ℝ)*(((-4:ℝ)*v 0 + (3:ℝ)*v 3)*v 0*v 3) = 0 := by
      linear_combination (288:ℝ)*m6 + (-468:ℝ)*m7 + (-108:ℝ)*m8 + (-180:ℝ)*m10 + (432:ℝ)*m18 + (272:ℝ)*m19 + (72:ℝ)*m20 + (-232:ℝ)*m21 + (-456:ℝ)*m22 + (-794:ℝ)*m25 + (584:ℝ)*m26 + (522:ℝ)*m27 + (232:ℝ)*m28 + (-172:ℝ)*m29 + (-798:ℝ)*m30 + (-282:ℝ)*m31 + (480:ℝ)*m32 + (136:ℝ)*m33 + (72:ℝ)*m36 + (-108:ℝ)*m39 + (54:ℝ)*m41 + (-243:ℝ)*m42 + (324:ℝ)*m43 + (108:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (216:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (3:ℝ)*v 4) = 0 := by
    have vanishes : (108:ℝ)*(((-1:ℝ)*v 0 + (3:ℝ)*v 4)*v 0*v 3) = 0 := by
      linear_combination (-18:ℝ)*m6 + (90:ℝ)*m7 + (-54:ℝ)*m8 + (72:ℝ)*m10 + (-108:ℝ)*m18 + (-44:ℝ)*m19 + (-18:ℝ)*m20 + (28:ℝ)*m21 + (96:ℝ)*m22 + (26:ℝ)*m25 + (-104:ℝ)*m26 + (18:ℝ)*m27 + (-28:ℝ)*m28 + (-77:ℝ)*m29 + (87:ℝ)*m30 + (48:ℝ)*m31 + (-192:ℝ)*m32 + (-76:ℝ)*m33 + (-18:ℝ)*m36 + (27:ℝ)*m39 + (81:ℝ)*m40 + (54:ℝ)*m44
    by_contra bad
    exact (mul_ne_zero (by norm_num : (108:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (1:ℝ)*v 5) = 0 := by
    have vanishes : (216:ℝ)*(((-4:ℝ)*v 0 + (1:ℝ)*v 5)*v 0*v 3) = 0 := by
      linear_combination (-108:ℝ)*m1 + (108:ℝ)*m2 + (261:ℝ)*m6 + (-900:ℝ)*m7 + (108:ℝ)*m8 + (-108:ℝ)*m9 + (-504:ℝ)*m10 + (108:ℝ)*m15 + (108:ℝ)*m16 + (432:ℝ)*m18 + (389:ℝ)*m19 + (-63:ℝ)*m20 + (-88:ℝ)*m21 + (-672:ℝ)*m22 + (-81:ℝ)*m23 + (27:ℝ)*m24 + (-614:ℝ)*m25 + (566:ℝ)*m26 + (468:ℝ)*m27 + (196:ℝ)*m28 + (-28:ℝ)*m29 + (-1014:ℝ)*m30 + (-390:ℝ)*m31 + (696:ℝ)*m32 + (424:ℝ)*m33 + (-36:ℝ)*m36 + (-162:ℝ)*m39 + (-162:ℝ)*m40 + (54:ℝ)*m41 + (-243:ℝ)*m42 + (324:ℝ)*m43
    by_contra bad
    exact (mul_ne_zero (by norm_num : (216:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz3)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram163
#print axioms Erdos132.NineIntegralGram163.spectrum
