import NineRhombus

namespace Erdos132.NineRationalSpectra07
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern155 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6da1684dab5b760b5b102113408 f v) :
    Agrees v [7,13,4,1,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,6,7,0⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 4 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨1,8,6,7,2⟩ : Frame) (by decide)
  change v 2+v 3-v 5-v 3 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨1,8,6,7,3⟩ : Frame) (by decide)
  change v 0+v 3-v 5-v 2 = v 8+v 5-v 3-v 3 at h2
  have h3 := row real (⟨1,8,6,7,4⟩ : Frame) (by decide)
  change v 4+v 5-v 2-v 0 = v 8+v 5-v 3-v 3 at h3
  have h4 := row real (⟨2,5,3,6,0⟩ : Frame) (by decide)
  change v 1+v 3-v 0-v 2 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-18:ℝ)*h0 + (-3:ℝ)*h1 + (19:ℝ)*h2 + (-11:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (5:ℝ)*h1 + (-6:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (-5:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (2:ℝ)*h1 + (-8:ℝ)*h2 + (5:ℝ)*h3

theorem pattern158 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9048a28038e08e3a224c80a3408 f v) :
    Agrees v [3,9,4,7,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,8,3⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,2,1,8,4⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 4 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,2,1,8,5⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 4 = v 8+v 1-v 0-v 0 at h3
  have h4 := row real (⟨2,8,5,7,4⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 2 = v 8+v 0-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h2 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (3:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h1

theorem pattern161 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92466424c6a14e2a528c12e3408 f v) :
    Agrees v [9,3,7,4,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,8,3⟩ : Frame) (by decide)
  change v 0+v 0-v 5-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,8,4⟩ : Frame) (by decide)
  change v 2+v 3-v 2-v 4 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,2,8,6⟩ : Frame) (by decide)
  change v 4+v 2-v 3-v 4 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨3,8,4,7,4⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0
  · change ((9:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (9:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (9:ℝ)*h2 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h1

theorem pattern167 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49252255456ab20515500163408 f v) :
    Agrees v [7,12,1,9,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,5,7,0⟩ : Frame) (by decide)
  change v 0+v 0-v 3-v 5 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨1,8,5,7,2⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 5 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨1,8,5,7,4⟩ : Frame) (by decide)
  change v 4+v 4-v 5-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨1,8,5,7,5⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨2,6,3,8,0⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 0 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-2:ℝ)*h2 + (-6:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (5:ℝ)*h1 + (2:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (3:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (5:ℝ)*h3

theorem pattern170 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9658257258c40ddaeb811763408 f v) :
    Agrees v [4,10,8,5,1,2] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,1,3,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 2 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨2,7,3,4,0⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 0-v 5-v 5 at h1
  have h2 := row real (⟨2,7,3,4,3⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 0 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨3,7,6,8,0⟩ : Frame) (by decide)
  change v 0+v 5-v 4-v 3 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨3,7,6,8,5⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 5 = v 8+v 5-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((10:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2
  · change ((4:ℤ):ℝ)*v 2 = ((8:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0
  · change ((4:ℤ):ℝ)*v 3 = ((5:ℤ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1/2:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((2:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h2

theorem pattern172 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24934d64bb4b36c55991c963408 f v) :
    Agrees v [13,1,9,4,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨2,3,5,6,0⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 4 = v 8+v 2-v 5-v 5 at h0
  have h1 := row real (⟨2,3,5,6,1⟩ : Frame) (by decide)
  change v 4+v 3-v 4-v 1 = v 8+v 2-v 5-v 5 at h1
  have h2 := row real (⟨2,3,5,6,4⟩ : Frame) (by decide)
  change v 4+v 1-v 1-v 3 = v 8+v 2-v 5-v 5 at h2
  have h3 := row real (⟨2,3,5,6,5⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 2-v 5-v 5 at h3
  have h4 := row real (⟨3,5,4,8,0⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 4 = v 8+v 5-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-10:ℝ)*h1 + (-1:ℝ)*h2 + (12:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-12:ℝ)*h1 + (-9:ℝ)*h2 + (17:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (-4:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-5:ℝ)*h1 + (6:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-4:ℝ)*h1 + (-3:ℝ)*h2 + (10:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern173 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49256a69569aa9caea905963408 f v) :
    Agrees v [9,12,1,4,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,3,2,7,0⟩ : Frame) (by decide)
  change v 0+v 0-v 1-v 5 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨1,3,2,7,2⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h1
  have h2 := row real (⟨1,3,2,7,4⟩ : Frame) (by decide)
  change v 4+v 3-v 4-v 2 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨1,3,2,7,5⟩ : Frame) (by decide)
  change v 4+v 2-v 3-v 2 = v 8+v 0-v 5-v 5 at h3
  have h4 := row real (⟨2,7,6,8,4⟩ : Frame) (by decide)
  change v 4+v 2-v 3-v 5 = v 8+v 5-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h1
  · change ((9:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-3:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (9:ℝ)*h2 + (-3:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (9:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1

theorem pattern174 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d32db34b1110d450901b290048 f v) :
    Agrees v [4,1,3,7,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,5,2⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 2 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,4,5,4⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,5,6⟩ : Frame) (by decide)
  change v 2+v 1-v 1-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,4,5,8⟩ : Frame) (by decide)
  change v 1+v 4-v 3-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,8,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 2 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-3:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1

end Erdos132.NineRationalSpectra07
#print axioms Erdos132.NineRationalSpectra07.pattern155
#print axioms Erdos132.NineRationalSpectra07.pattern158
#print axioms Erdos132.NineRationalSpectra07.pattern161
#print axioms Erdos132.NineRationalSpectra07.pattern167
#print axioms Erdos132.NineRationalSpectra07.pattern170
#print axioms Erdos132.NineRationalSpectra07.pattern172
#print axioms Erdos132.NineRationalSpectra07.pattern173
#print axioms Erdos132.NineRationalSpectra07.pattern174
