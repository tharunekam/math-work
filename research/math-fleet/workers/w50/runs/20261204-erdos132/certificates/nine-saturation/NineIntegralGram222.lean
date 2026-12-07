import NineGramPencil

namespace Erdos132.NineIntegralGram222
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 222. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb55b2ca94ae2b235126ed8da448 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-13:ℝ)*v 0 + (16:ℝ)*v 1) = 0 ∧
    ((-3:ℝ)*v 0 + (16:ℝ)*v 2) = 0 ∧
    ((-7:ℝ)*v 0 + (16:ℝ)*v 3) = 0 ∧
    ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 ∧
    ((-1:ℝ)*v 0 + (16:ℝ)*v 5) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have nz2 : v 2 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 4) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 1-v 5) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 1-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 2-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 2-v 3)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 3-v 5)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 3-v 4)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 4-v 2)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 2-v 4) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 2-v 3)=0 at m6
  simp only [cofactor,zero] at m6
  have m7 := minor real 1 2 3 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 3-v 5)=0 at m7
  simp only [cofactor,zero] at m7
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 3-v 4)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 4-v 2)=0 at m9
  simp only [cofactor,zero] at m9
  have m12 := minor real 1 2 3 2 3 4
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 2-v 3) (v 1+v 1-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4)=0 at m12
  simp only [cofactor,zero] at m12
  have m14 := minor real 1 2 3 2 3 8
  change cofactor (v 0+v 1-v 5) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 1-v 2) (v 1+v 4-v 2) (v 1+v 1-v 2) (v 1+v 1-v 8) (v 1+v 4-v 2)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 2-v 3) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 2-v 4) (v 1+v 1-v 2) (v 1+v 2-v 4) (v 1+v 2-v 3)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 1+v 1-v 2) (v 1+v 2-v 4) (v 1+v 3-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 3 2 4 7
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 3-v 5) (v 1+v 1-v 2) (v 1+v 2-v 4) (v 1+v 3-v 4)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 3 2 4 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 1+v 4-v 2) (v 1+v 1-v 2) (v 1+v 2-v 4) (v 1+v 4-v 2)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 3 2 5 6
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 1+v 1-v 2) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 3 2 5 8
  change cofactor (v 0+v 1-v 5) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 1+v 1-v 2) (v 1+v 2-v 3) (v 1+v 4-v 2)=0 at m20
  simp only [cofactor,zero] at m20
  have m23 := minor real 1 2 3 4 5 6
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 2-v 3) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 1+v 3-v 5)=0 at m23
  unfold cofactor at m23
  have m24 := minor real 1 2 3 4 5 8
  change cofactor (v 0+v 2-v 3) (v 0+v 2-v 3) (v 0+v 4-v 4) (v 1+v 2-v 3) (v 1+v 2-v 4) (v 1+v 4-v 2) (v 1+v 2-v 4) (v 1+v 2-v 3) (v 1+v 4-v 2)=0 at m24
  unfold cofactor at m24
  have m26 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 8)=0 at m26
  simp only [cofactor,zero] at m26
  have m27 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 2-v 2)=0 at m27
  simp only [cofactor,zero] at m27
  have m28 := minor real 1 2 4 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m29 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 3-v 5) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 3-v 4)=0 at m29
  simp only [cofactor,zero] at m29
  have m30 := minor real 1 2 4 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 8) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 1-v 3) (v 2+v 4-v 5)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 2-v 3) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 2-v 8)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 4 1 3 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 3-v 5)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 4 1 3 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 5) (v 0+v 4-v 4) (v 1+v 0-v 5) (v 1+v 1-v 2) (v 1+v 4-v 2) (v 2+v 0-v 3) (v 2+v 1-v 4) (v 2+v 4-v 5)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 2-v 3) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 2-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 2-v 2)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 4 1 4 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 3) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 8) (v 2+v 3-v 5)=0 at m35
  simp only [cofactor,zero] at m35
  have m38 := minor real 1 2 4 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 3) (v 0+v 3-v 2) (v 1+v 0-v 5) (v 1+v 2-v 4) (v 1+v 3-v 4) (v 2+v 0-v 3) (v 2+v 2-v 2) (v 2+v 3-v 5)=0 at m38
  simp only [cofactor,zero] at m38
  have c1 : ((-13:ℝ)*v 0 + (16:ℝ)*v 1) = 0 := by
    have vanishes : (30:ℝ)*(((-13:ℝ)*v 0 + (16:ℝ)*v 1)*v 0*v 2) = 0 := by
      linear_combination (160:ℝ)*m0 + (97:ℝ)*m1 + (-89:ℝ)*m2 + (133:ℝ)*m3 + (309:ℝ)*m4 + (30:ℝ)*m5 + (124:ℝ)*m6 + (-424:ℝ)*m7 + (-248:ℝ)*m8 + (200:ℝ)*m9 + (62:ℝ)*m12 + (-62:ℝ)*m14 + (124:ℝ)*m15 + (-186:ℝ)*m16 + (-62:ℝ)*m17 + (186:ℝ)*m18 + (124:ℝ)*m19 + (248:ℝ)*m20 + (-248:ℝ)*m23 + (-248:ℝ)*m24 + (-310:ℝ)*m26 + (320:ℝ)*m27 + (-310:ℝ)*m28 + (-176:ℝ)*m29 + (386:ℝ)*m30 + (-10:ℝ)*m31 + (486:ℝ)*m32 + (-386:ℝ)*m33 + (-124:ℝ)*m34 + (124:ℝ)*m35 + (-124:ℝ)*m38
    by_contra bad
    exact (mul_ne_zero (by norm_num : (30:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c2 : ((-3:ℝ)*v 0 + (16:ℝ)*v 2) = 0 := by
    have vanishes : (30:ℝ)*(((-3:ℝ)*v 0 + (16:ℝ)*v 2)*v 0*v 2) = 0 := by
      linear_combination (-320:ℝ)*m0 + (31:ℝ)*m1 + (313:ℝ)*m2 + (-101:ℝ)*m3 + (-213:ℝ)*m4 + (-30:ℝ)*m5 + (-188:ℝ)*m6 + (488:ℝ)*m7 + (376:ℝ)*m8 + (-40:ℝ)*m9 + (-94:ℝ)*m12 + (94:ℝ)*m14 + (-188:ℝ)*m15 + (282:ℝ)*m16 + (94:ℝ)*m17 + (-282:ℝ)*m18 + (-188:ℝ)*m19 + (-376:ℝ)*m20 + (376:ℝ)*m23 + (376:ℝ)*m24 + (470:ℝ)*m26 + (-640:ℝ)*m27 + (470:ℝ)*m28 + (112:ℝ)*m29 + (-322:ℝ)*m30 + (170:ℝ)*m31 + (-582:ℝ)*m32 + (322:ℝ)*m33 + (188:ℝ)*m34 + (-188:ℝ)*m35 + (188:ℝ)*m38
    by_contra bad
    exact (mul_ne_zero (by norm_num : (30:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c3 : ((-7:ℝ)*v 0 + (16:ℝ)*v 3) = 0 := by
    have vanishes : (30:ℝ)*(((-7:ℝ)*v 0 + (16:ℝ)*v 3)*v 0*v 2) = 0 := by
      linear_combination (160:ℝ)*m0 + (-29:ℝ)*m1 + (-107:ℝ)*m2 + (79:ℝ)*m3 + (-33:ℝ)*m4 + (90:ℝ)*m5 + (52:ℝ)*m6 + (8:ℝ)*m7 + (-104:ℝ)*m8 + (-40:ℝ)*m9 + (26:ℝ)*m12 + (-26:ℝ)*m14 + (52:ℝ)*m15 + (-78:ℝ)*m16 + (-26:ℝ)*m17 + (78:ℝ)*m18 + (52:ℝ)*m19 + (104:ℝ)*m20 + (-104:ℝ)*m23 + (-104:ℝ)*m24 + (-130:ℝ)*m26 + (320:ℝ)*m27 + (-130:ℝ)*m28 + (112:ℝ)*m29 + (38:ℝ)*m30 + (-190:ℝ)*m31 + (18:ℝ)*m32 + (-38:ℝ)*m33 + (-52:ℝ)*m34 + (52:ℝ)*m35 + (-52:ℝ)*m38
    by_contra bad
    exact (mul_ne_zero (by norm_num : (30:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c4 : ((-1:ℝ)*v 0 + (4:ℝ)*v 4) = 0 := by
    have vanishes : (10:ℝ)*(((-1:ℝ)*v 0 + (4:ℝ)*v 4)*v 0*v 2) = 0 := by
      linear_combination (-20:ℝ)*m0 + (-1:ℝ)*m1 + (17:ℝ)*m2 + (-9:ℝ)*m3 + (-17:ℝ)*m4 + (10:ℝ)*m5 + (-12:ℝ)*m6 + (32:ℝ)*m7 + (24:ℝ)*m8 + (-6:ℝ)*m12 + (6:ℝ)*m14 + (-12:ℝ)*m15 + (18:ℝ)*m16 + (6:ℝ)*m17 + (-18:ℝ)*m18 + (-12:ℝ)*m19 + (-24:ℝ)*m20 + (24:ℝ)*m23 + (24:ℝ)*m24 + (30:ℝ)*m26 + (-40:ℝ)*m27 + (30:ℝ)*m28 + (8:ℝ)*m29 + (-18:ℝ)*m30 + (10:ℝ)*m31 + (-38:ℝ)*m32 + (18:ℝ)*m33 + (12:ℝ)*m34 + (-12:ℝ)*m35 + (12:ℝ)*m38
    by_contra bad
    exact (mul_ne_zero (by norm_num : (10:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  have c5 : ((-1:ℝ)*v 0 + (16:ℝ)*v 5) = 0 := by
    have vanishes : (30:ℝ)*(((-1:ℝ)*v 0 + (16:ℝ)*v 5)*v 0*v 2) = 0 := by
      linear_combination (-320:ℝ)*m0 + (-11:ℝ)*m1 + (307:ℝ)*m2 + (-119:ℝ)*m3 + (-327:ℝ)*m4 + (150:ℝ)*m5 + (-212:ℝ)*m6 + (632:ℝ)*m7 + (424:ℝ)*m8 + (-280:ℝ)*m9 + (-106:ℝ)*m12 + (106:ℝ)*m14 + (-212:ℝ)*m15 + (318:ℝ)*m16 + (106:ℝ)*m17 + (-318:ℝ)*m18 + (-212:ℝ)*m19 + (-424:ℝ)*m20 + (424:ℝ)*m23 + (424:ℝ)*m24 + (530:ℝ)*m26 + (-640:ℝ)*m27 + (530:ℝ)*m28 + (208:ℝ)*m29 + (-598:ℝ)*m30 + (110:ℝ)*m31 + (-738:ℝ)*m32 + (598:ℝ)*m33 + (212:ℝ)*m34 + (-212:ℝ)*m35 + (212:ℝ)*m38
    by_contra bad
    exact (mul_ne_zero (by norm_num : (30:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz2)) vanishes
  exact ⟨c1,c2,c3,c4,c5⟩

end Erdos132.NineIntegralGram222
#print axioms Erdos132.NineIntegralGram222.spectrum
