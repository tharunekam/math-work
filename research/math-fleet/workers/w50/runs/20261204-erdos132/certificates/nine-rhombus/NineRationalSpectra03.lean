import NineRhombus

namespace Erdos132.NineRationalSpectra03
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern084 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4a21141224dc4da11a4c18da440 f v) :
    Agrees v [4,8,1,5,2] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,1,2,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 1 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,8,4,5,1⟩ : Frame) (by decide)
  change v 0+v 4-v 3-v 2 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,8,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 4 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨4,6,5,7,0⟩ : Frame) (by decide)
  change v 2+v 3-v 2-v 3 = v 8+v 0-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((8:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0
  · change ((4:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((5:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((2:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h3

theorem pattern085 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x108008800927046a381a8da440 f v) :
    Agrees v [1,9,3,7,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,5,1⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,4,5,8⟩ : Frame) (by decide)
  change v 4+v 0-v 0-v 0 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨3,4,7,8,1⟩ : Frame) (by decide)
  change v 3+v 0-v 4-v 2 = v 8+v 2-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-4:ℝ)*h1 + (-3:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-4:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3

theorem pattern089 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d88db043623820248762843440 f v) :
    Agrees v [3,7,9,1,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,2,6,1⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 0 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨0,4,2,6,2⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,4,2,6,3⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 3 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨0,4,2,6,5⟩ : Frame) (by decide)
  change v 3+v 1-v 4-v 3 = v 8+v 2-v 0-v 0 at h3
  have h4 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 1 = v 8+v 0-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-6:ℝ)*h1

theorem pattern094 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9215119242db664b114c850b440 f v) :
    Agrees v [9,3,4,7,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,6,2⟩ : Frame) (by decide)
  change v 0+v 0-v 5-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,3,6,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,6,4⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 4 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨2,6,4,5,0⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 3 = v 8+v 1-v 4-v 4 at h3
  have h4 := row real (⟨2,6,4,5,4⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1
  · change ((9:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h1 + (-9:ℝ)*h2 + (-9:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h1

theorem pattern101 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d628b45a98ad2012ae10d3440 f v) :
    Agrees v [3,9,7,4,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,8,1⟩ : Frame) (by decide)
  change v 0+v 4-v 1-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,2,8,2⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,3,2,8,4⟩ : Frame) (by decide)
  change v 2+v 3-v 2-v 5 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,3,2,8,6⟩ : Frame) (by decide)
  change v 2+v 5-v 3-v 5 = v 8+v 1-v 0-v 0 at h3
  have h4 := row real (⟨3,8,6,7,4⟩ : Frame) (by decide)
  change v 3+v 5-v 5-v 0 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1
  · change ((3:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((12:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-6:ℝ)*h1
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h4

theorem pattern104 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6dc65b24b6e33134cb521b13440 f v) :
    Agrees v [13,3,7,1,4,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,6,8,0⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 5 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨1,7,6,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 3 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨1,7,6,8,3⟩ : Frame) (by decide)
  change v 4+v 3-v 3-v 1 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨1,7,6,8,5⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 4 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 5-v 2-v 4 = v 8+v 1-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (14:ℝ)*h1 + (8:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (11:ℝ)*h1 + (10:ℝ)*h2 + (-1:ℝ)*h3 + (-7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (9:ℝ)*h1 + (7:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (10:ℝ)*h1 + (15:ℝ)*h2 + (-8:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h1 + (11:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4

theorem pattern105 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x924aa449594974888d855b13440 f v) :
    Agrees v [13,7,3,9,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,4,6,1⟩ : Frame) (by decide)
  change v 0+v 4-v 1-v 5 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,5,4,6,2⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 5 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,5,4,6,3⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 4 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,5,4,6,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨4,6,7,8,1⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 2 = v 8+v 2-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (-5:ℝ)*h2 + (11:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-9:ℝ)*h1 + (-15:ℝ)*h2 + (20:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-6:ℝ)*h2 + (8:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-4:ℝ)*h1 + (2:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4

theorem pattern107 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x2412c921c09045321a29409b440 f v) :
    Agrees v [3,1,7,4,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,1,2,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,8,1,2,3⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 1 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,2,4⟩ : Frame) (by decide)
  change v 2+v 1-v 2-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨4,5,7,8,0⟩ : Frame) (by decide)
  change v 2+v 3-v 2-v 0 = v 8+v 0-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0

end Erdos132.NineRationalSpectra03
#print axioms Erdos132.NineRationalSpectra03.pattern084
#print axioms Erdos132.NineRationalSpectra03.pattern085
#print axioms Erdos132.NineRationalSpectra03.pattern089
#print axioms Erdos132.NineRationalSpectra03.pattern094
#print axioms Erdos132.NineRationalSpectra03.pattern101
#print axioms Erdos132.NineRationalSpectra03.pattern104
#print axioms Erdos132.NineRationalSpectra03.pattern105
#print axioms Erdos132.NineRationalSpectra03.pattern107
