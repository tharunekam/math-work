import NineGramPencil

namespace Erdos132.NineIntegralGram504
open Erdos132.NineRhombus (Site Realizes diagonal)
open Erdos132.NineGramPencil (cofactor minor positive)
open Erdos132.RhombusPolarization (Plane)
set_option maxRecDepth 80000
set_option maxHeartbeats 18000000

/-- The normalized projective equations for public nine-site pattern 504. -/
theorem spectrum (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9360d00386065a0c428a60b688 f v)
    (distinct : ∀ i < 6, ∀ j < 6, i≠j → v i≠v j) :
    ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 2) = 0 ∧
    ((-1:ℝ)*v 1 + (2:ℝ)*v 3) = 0 ∧
    ((-4:ℝ)*v 0 + (-3:ℝ)*v 1 + (2:ℝ)*v 4) = 0 ∧
    ((-4:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 5) = 0 ∧
    ((4:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
  have zero := diagonal real
  have nz0 : v 0 ≠ 0 := ne_of_gt (positive real (i := 0) (j := 1) (by decide))
  have m0 := minor real 1 2 3 1 2 3
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 2-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 2-v 8)=0 at m0
  simp only [cofactor,zero] at m0
  have m1 := minor real 1 2 3 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 4)=0 at m1
  simp only [cofactor,zero] at m1
  have m2 := minor real 1 2 3 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 3-v 1)=0 at m2
  simp only [cofactor,zero] at m2
  have m3 := minor real 1 2 3 1 2 6
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 1-v 1) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 1-v 4)=0 at m3
  simp only [cofactor,zero] at m3
  have m4 := minor real 1 2 3 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 1-v 0) (v 2+v 0-v 3)=0 at m4
  simp only [cofactor,zero] at m4
  have m5 := minor real 1 2 3 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 4)=0 at m5
  simp only [cofactor,zero] at m5
  have m6 := minor real 1 2 3 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 3) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 3-v 1)=0 at m6
  simp only [cofactor,zero] at m6
  have m8 := minor real 1 2 3 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 0-v 3)=0 at m8
  simp only [cofactor,zero] at m8
  have m9 := minor real 1 2 3 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 0-v 3) (v 2+v 0-v 1) (v 2+v 3-v 1) (v 2+v 0-v 3)=0 at m9
  simp only [cofactor,zero] at m9
  have m10 := minor real 1 2 3 2 4 5
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 3-v 3) (v 2+v 1-v 0) (v 2+v 3-v 4) (v 2+v 3-v 1)=0 at m10
  simp only [cofactor,zero] at m10
  have m11 := minor real 1 2 3 2 4 6
  change cofactor (v 0+v 1-v 2) (v 0+v 3-v 2) (v 0+v 1-v 4) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 2+v 1-v 0) (v 2+v 3-v 4) (v 2+v 1-v 4)=0 at m11
  simp only [cofactor,zero] at m11
  have m13 := minor real 1 2 3 4 6 7
  change cofactor (v 0+v 3-v 2) (v 0+v 1-v 4) (v 0+v 0-v 0) (v 1+v 3-v 2) (v 1+v 1-v 1) (v 1+v 0-v 3) (v 2+v 3-v 4) (v 2+v 1-v 4) (v 2+v 0-v 3)=0 at m13
  unfold cofactor at m13
  have m14 := minor real 1 2 4 1 2 4
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 2) (v 3+v 0-v 2) (v 3+v 1-v 2) (v 3+v 3-v 8)=0 at m14
  simp only [cofactor,zero] at m14
  have m15 := minor real 1 2 4 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 3+v 0-v 2) (v 3+v 1-v 2) (v 3+v 3-v 0)=0 at m15
  simp only [cofactor,zero] at m15
  have m16 := minor real 1 2 4 1 2 7
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 0-v 3) (v 3+v 0-v 2) (v 3+v 1-v 2) (v 3+v 0-v 5)=0 at m16
  simp only [cofactor,zero] at m16
  have m17 := minor real 1 2 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 2) (v 3+v 0-v 2) (v 3+v 2-v 4) (v 3+v 3-v 8)=0 at m17
  simp only [cofactor,zero] at m17
  have m18 := minor real 1 2 4 1 3 7
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 3+v 0-v 2) (v 3+v 2-v 4) (v 3+v 0-v 5)=0 at m18
  simp only [cofactor,zero] at m18
  have m19 := minor real 1 2 4 1 4 5
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 3) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 3-v 0)=0 at m19
  simp only [cofactor,zero] at m19
  have m20 := minor real 1 2 4 1 4 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 0-v 3) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 0-v 5)=0 at m20
  simp only [cofactor,zero] at m20
  have m21 := minor real 1 2 4 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 0-v 3) (v 3+v 0-v 2) (v 3+v 3-v 0) (v 3+v 0-v 5)=0 at m21
  simp only [cofactor,zero] at m21
  have m24 := minor real 1 2 4 2 3 7
  change cofactor (v 0+v 1-v 2) (v 0+v 2-v 1) (v 0+v 0-v 0) (v 1+v 1-v 8) (v 1+v 2-v 0) (v 1+v 0-v 3) (v 3+v 1-v 2) (v 3+v 2-v 4) (v 3+v 0-v 5)=0 at m24
  simp only [cofactor,zero] at m24
  have m28 := minor real 1 2 4 4 5 7
  change cofactor (v 0+v 3-v 2) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 3-v 2) (v 1+v 3-v 3) (v 1+v 0-v 3) (v 3+v 3-v 8) (v 3+v 3-v 0) (v 3+v 0-v 5)=0 at m28
  simp only [cofactor,zero] at m28
  have m30 := minor real 1 2 5 1 2 5
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 3) (v 3+v 0-v 1) (v 3+v 1-v 3) (v 3+v 3-v 8)=0 at m30
  simp only [cofactor,zero] at m30
  have m31 := minor real 1 2 5 1 3 5
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 1) (v 1+v 0-v 2) (v 1+v 2-v 0) (v 1+v 3-v 3) (v 3+v 0-v 1) (v 3+v 2-v 1) (v 3+v 3-v 8)=0 at m31
  simp only [cofactor,zero] at m31
  have m32 := minor real 1 2 5 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 1-v 1) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 1-v 0)=0 at m32
  simp only [cofactor,zero] at m32
  have m33 := minor real 1 2 5 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 1+v 0-v 2) (v 1+v 3-v 3) (v 1+v 0-v 3) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 0-v 3)=0 at m33
  simp only [cofactor,zero] at m33
  have m34 := minor real 1 2 7 1 2 8
  change cofactor (v 0+v 0-v 8) (v 0+v 1-v 2) (v 0+v 3-v 3) (v 1+v 0-v 2) (v 1+v 1-v 8) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 1-v 3) (v 0+v 3-v 0)=0 at m34
  simp only [cofactor,zero] at m34
  have m35 := minor real 1 2 7 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 3) (v 1+v 0-v 2) (v 1+v 3-v 2) (v 1+v 3-v 0) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 0+v 3-v 0)=0 at m35
  simp only [cofactor,zero] at m35
  have m37 := minor real 1 3 4 1 3 4
  change cofactor (v 0+v 0-v 8) (v 0+v 2-v 1) (v 0+v 3-v 2) (v 2+v 0-v 1) (v 2+v 2-v 8) (v 2+v 3-v 4) (v 3+v 0-v 2) (v 3+v 2-v 4) (v 3+v 3-v 8)=0 at m37
  simp only [cofactor,zero] at m37
  have m39 := minor real 1 3 4 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 3) (v 2+v 0-v 1) (v 2+v 3-v 4) (v 2+v 3-v 0) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 3-v 1)=0 at m39
  simp only [cofactor,zero] at m39
  have m42 := minor real 1 4 5 1 5 7
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 0-v 0) (v 3+v 0-v 2) (v 3+v 3-v 0) (v 3+v 0-v 5) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 0-v 3)=0 at m42
  simp only [cofactor,zero] at m42
  have m44 := minor real 1 4 7 1 4 8
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 2) (v 0+v 3-v 3) (v 3+v 0-v 2) (v 3+v 3-v 8) (v 3+v 3-v 1) (v 0+v 0-v 0) (v 0+v 3-v 5) (v 0+v 3-v 0)=0 at m44
  simp only [cofactor,zero] at m44
  have m45 := minor real 1 4 7 1 7 8
  change cofactor (v 0+v 0-v 8) (v 0+v 0-v 0) (v 0+v 3-v 3) (v 3+v 0-v 2) (v 3+v 0-v 5) (v 3+v 3-v 1) (v 0+v 0-v 0) (v 0+v 0-v 8) (v 0+v 3-v 0)=0 at m45
  simp only [cofactor,zero] at m45
  have m49 := minor real 1 5 6 1 5 6
  change cofactor (v 0+v 0-v 8) (v 0+v 3-v 1) (v 0+v 1-v 4) (v 3+v 0-v 1) (v 3+v 3-v 8) (v 3+v 1-v 0) (v 1+v 0-v 4) (v 1+v 3-v 0) (v 1+v 1-v 8)=0 at m49
  simp only [cofactor,zero] at m49
  have c2 : ((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 2) = 0 := by
    have vanishes : (48:ℝ)*(((-1:ℝ)*v 0 + (-1:ℝ)*v 1 + (1:ℝ)*v 2)*v 0*v 0) = 0 := by
      linear_combination (19:ℝ)*m0 + (20:ℝ)*m1 + (14:ℝ)*m2 + (-30:ℝ)*m3 + (-40:ℝ)*m4 + (8:ℝ)*m5 + (-64:ℝ)*m6 + (48:ℝ)*m8 + (-8:ℝ)*m9 + (16:ℝ)*m10 + (-24:ℝ)*m11 + (48:ℝ)*m13 + (-32:ℝ)*m14 + (-16:ℝ)*m15 + (-16:ℝ)*m19 + (8:ℝ)*m30 + (16:ℝ)*m31 + (-16:ℝ)*m32 + (16:ℝ)*m33 + (24:ℝ)*m37 + (-24:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (48:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c3 : ((-1:ℝ)*v 1 + (2:ℝ)*v 3) = 0 := by
    have vanishes : (1152:ℝ)*(((-1:ℝ)*v 1 + (2:ℝ)*v 3)*v 0*v 0) = 0 := by
      linear_combination (-231:ℝ)*m0 + (-252:ℝ)*m1 + (-156:ℝ)*m2 + (360:ℝ)*m3 + (312:ℝ)*m4 + (-132:ℝ)*m5 + (696:ℝ)*m6 + (-480:ℝ)*m8 + (32:ℝ)*m9 + (-192:ℝ)*m10 + (288:ℝ)*m11 + (-576:ℝ)*m13 + (408:ℝ)*m14 + (208:ℝ)*m15 + (-120:ℝ)*m16 + (24:ℝ)*m17 + (-72:ℝ)*m18 + (288:ℝ)*m19 + (192:ℝ)*m21 + (48:ℝ)*m24 + (-192:ℝ)*m28 + (-96:ℝ)*m30 + (-160:ℝ)*m31 + (192:ℝ)*m32 + (-288:ℝ)*m33 + (96:ℝ)*m34 + (-96:ℝ)*m35 + (-288:ℝ)*m37 + (-192:ℝ)*m42 + (-192:ℝ)*m44 + (-576:ℝ)*m45 + (288:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1152:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c4 : ((-4:ℝ)*v 0 + (-3:ℝ)*v 1 + (2:ℝ)*v 4) = 0 := by
    have vanishes : (1152:ℝ)*(((-4:ℝ)*v 0 + (-3:ℝ)*v 1 + (2:ℝ)*v 4)*v 0*v 0) = 0 := by
      linear_combination (1623:ℝ)*m0 + (1116:ℝ)*m1 + (-420:ℝ)*m2 + (-1512:ℝ)*m3 + (-3384:ℝ)*m4 + (1764:ℝ)*m5 + (-1464:ℝ)*m6 + (3168:ℝ)*m8 + (-1952:ℝ)*m9 + (576:ℝ)*m10 + (-1440:ℝ)*m11 + (2880:ℝ)*m13 + (-2328:ℝ)*m14 + (-208:ℝ)*m15 + (120:ℝ)*m16 + (-792:ℝ)*m17 + (72:ℝ)*m18 + (-2592:ℝ)*m19 + (-192:ℝ)*m21 + (-48:ℝ)*m24 + (192:ℝ)*m28 + (96:ℝ)*m30 + (928:ℝ)*m31 + (-1728:ℝ)*m32 + (1824:ℝ)*m33 + (-96:ℝ)*m34 + (96:ℝ)*m35 + (1440:ℝ)*m37 + (-768:ℝ)*m39 + (192:ℝ)*m42 + (192:ℝ)*m44 + (576:ℝ)*m45 + (-1440:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1152:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c5 : ((-4:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 5) = 0 := by
    have vanishes : (1152:ℝ)*(((-4:ℝ)*v 0 + (-1:ℝ)*v 1 + (2:ℝ)*v 5)*v 0*v 0) = 0 := by
      linear_combination (915:ℝ)*m0 + (492:ℝ)*m1 + (-132:ℝ)*m2 + (-1080:ℝ)*m3 + (-312:ℝ)*m4 + (756:ℝ)*m5 + (-1368:ℝ)*m6 + (96:ℝ)*m8 + (-736:ℝ)*m9 + (576:ℝ)*m10 + (-864:ℝ)*m11 + (1728:ℝ)*m13 + (-1272:ℝ)*m14 + (112:ℝ)*m15 + (24:ℝ)*m16 + (-696:ℝ)*m17 + (936:ℝ)*m18 + (-2208:ℝ)*m19 + (1152:ℝ)*m20 + (-2112:ℝ)*m21 + (-240:ℝ)*m24 + (960:ℝ)*m28 + (288:ℝ)*m30 + (224:ℝ)*m31 + (-576:ℝ)*m32 + (2208:ℝ)*m33 + (96:ℝ)*m34 + (-672:ℝ)*m35 + (864:ℝ)*m37 + (960:ℝ)*m42 + (960:ℝ)*m44 + (576:ℝ)*m45 + (-864:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (1152:ℝ) ≠ 0) (mul_ne_zero (mul_ne_zero bad nz0) nz0)) vanishes
  have c1 : ((4:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2) = 0 := by
    have vanishes : (576:ℝ)*(((4:ℝ)*v 0^2 + (-8:ℝ)*v 0*v 1 + (1:ℝ)*v 1^2)*v 0) = 0 := by
      linear_combination (393:ℝ)*m0 + (420:ℝ)*m1 + (-72:ℝ)*m2 + (-540:ℝ)*m3 + (-192:ℝ)*m4 + (36:ℝ)*m5 + (-1368:ℝ)*m6 + (1680:ℝ)*m8 + (128:ℝ)*m9 + (288:ℝ)*m10 + (-432:ℝ)*m11 + (864:ℝ)*m13 + (-1128:ℝ)*m14 + (784:ℝ)*m15 + (-120:ℝ)*m16 + (168:ℝ)*m17 + (-648:ℝ)*m18 + (960:ℝ)*m19 + (-576:ℝ)*m20 + (768:ℝ)*m21 + (48:ℝ)*m24 + (-192:ℝ)*m28 + (-336:ℝ)*m30 + (176:ℝ)*m31 + (-288:ℝ)*m32 + (-960:ℝ)*m33 + (528:ℝ)*m34 + (-672:ℝ)*m35 + (432:ℝ)*m37 + (-192:ℝ)*m42 + (-192:ℝ)*m44 + (-576:ℝ)*m45 + (-432:ℝ)*m49
    by_contra bad
    exact (mul_ne_zero (by norm_num : (576:ℝ) ≠ 0) (mul_ne_zero bad nz0)) vanishes
  exact ⟨c2,c3,c4,c5,c1⟩

end Erdos132.NineIntegralGram504
#print axioms Erdos132.NineIntegralGram504.spectrum
