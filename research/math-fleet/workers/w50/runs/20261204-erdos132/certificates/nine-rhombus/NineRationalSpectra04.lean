import NineRhombus

namespace Erdos132.NineRationalSpectra04
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern115 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49245424c4e444d70b4c42e3440 f v) :
    Agrees v [13,3,1,7,4,9] := by
  have zero := diagonal real
  have h0 := row real (⟨2,4,5,6,0⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 4 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨2,4,5,6,1⟩ : Frame) (by decide)
  change v 4+v 3-v 2-v 3 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨2,4,5,6,5⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨5,6,7,8,0⟩ : Frame) (by decide)
  change v 3+v 4-v 3-v 1 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨5,6,7,8,1⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 4 = v 8+v 1-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-8:ℝ)*h1 + (11:ℝ)*h2 + (2:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (8:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (3:ℝ)*h1 + (4:ℝ)*h2 + (-4:ℝ)*h3 + (6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-24:ℝ)*h1 + (20:ℝ)*h2 + (6:ℝ)*h3 + (-9:ℝ)*h4

theorem pattern119 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24984996136996171d2d5763440 f v) :
    Agrees v [13,1,9,7,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨2,7,4,8,0⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 3 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨2,7,4,8,1⟩ : Frame) (by decide)
  change v 5+v 3-v 3-v 4 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨2,7,4,8,3⟩ : Frame) (by decide)
  change v 3+v 1-v 5-v 4 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨2,7,4,8,4⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 2+v 4-v 5-v 3 = v 8+v 4-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (-2:ℝ)*h2 + (9:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (8:ℝ)*h1 + (-5:ℝ)*h2 + (3:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (11:ℝ)*h3 + (-7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (-6:ℝ)*h2 + (14:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (5:ℝ)*h1 + (-8:ℝ)*h2 + (10:ℝ)*h3 + (-4:ℝ)*h4

theorem pattern121 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x492a6a26a52a35494a8e9963440 f v) :
    Agrees v [13,4,1,9,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,3,8,0⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 4 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨1,4,3,8,2⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 2 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨1,4,3,8,3⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 5 = v 8+v 5-v 2-v 2 at h3
  have h4 := row real (⟨3,8,6,7,2⟩ : Frame) (by decide)
  change v 4+v 2-v 5-v 1 = v 8+v 5-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (8:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-24:ℝ)*h1 + (20:ℝ)*h2 + (6:ℝ)*h3 + (-9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (3:ℝ)*h1 + (4:ℝ)*h2 + (-4:ℝ)*h3 + (6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-8:ℝ)*h1 + (11:ℝ)*h2 + (2:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern122 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6ab6d4694d346b0d32428ca008 f v) :
    Agrees v [13,4,3,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨4,6,7,8,0⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 4 = v 8+v 2-v 5-v 5 at h0
  have h1 := row real (⟨4,6,7,8,1⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 3 = v 8+v 2-v 5-v 5 at h1
  have h2 := row real (⟨4,6,7,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 1-v 5 = v 8+v 2-v 5-v 5 at h2
  have h3 := row real (⟨5,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 3 = v 8+v 2-v 5-v 5 at h3
  have h4 := row real (⟨5,8,6,7,2⟩ : Frame) (by decide)
  change v 5+v 3-v 1-v 2 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (15:ℝ)*h1 + (10:ℝ)*h2 + (-4:ℝ)*h3 + (-8:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (8:ℝ)*h1 + (14:ℝ)*h2 + (-3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (10:ℝ)*h1 + (11:ℝ)*h2 + (-7:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (11:ℝ)*h1 + (3:ℝ)*h2 + (4:ℝ)*h3 + (-5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (7:ℝ)*h1 + (9:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4

theorem pattern127 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4db2d922a5455186b9004d0208 f v) :
    Agrees v [13,4,7,9,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨1,6,4,5,0⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 0 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨1,6,4,5,2⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 2 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨1,6,4,5,4⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨1,6,4,5,7⟩ : Frame) (by decide)
  change v 5+v 1-v 5-v 5 = v 8+v 3-v 4-v 4 at h3
  have h4 := row real (⟨4,5,7,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 2 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-7:ℝ)*h1 + (9:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h1 + (6:ℝ)*h2 + (-5:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (17:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (10:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-5:ℝ)*h1 + (12:ℝ)*h2 + (-10:ℝ)*h3 + (4:ℝ)*h4

theorem pattern128 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6e36dd71bb21090248283282208 f v) :
    Agrees v [4,1,7,3,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,3,6,3⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,6,4⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,3,6,8⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨3,5,7,8,2⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 1 = v 8+v 4-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1

theorem pattern129 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6e36dd71bb21441448283282208 f v) :
    Agrees v [4,1,7,3,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 1 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,3,6,3⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,6,4⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,3,6,8⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,4,8,4⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1

theorem pattern130 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x2494d16d121260a85a203682208 f v) :
    Agrees v [7,1,3,4,9] := by
  have zero := diagonal real
  have h0 := row real (⟨2,3,4,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 1-v 3 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨2,3,4,8,1⟩ : Frame) (by decide)
  change v 3+v 0-v 0-v 1 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨2,3,4,8,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 2 = v 8+v 2-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h3

end Erdos132.NineRationalSpectra04
#print axioms Erdos132.NineRationalSpectra04.pattern115
#print axioms Erdos132.NineRationalSpectra04.pattern119
#print axioms Erdos132.NineRationalSpectra04.pattern121
#print axioms Erdos132.NineRationalSpectra04.pattern122
#print axioms Erdos132.NineRationalSpectra04.pattern127
#print axioms Erdos132.NineRationalSpectra04.pattern128
#print axioms Erdos132.NineRationalSpectra04.pattern129
#print axioms Erdos132.NineRationalSpectra04.pattern130
