import NineRhombus

namespace Erdos132.NineRationalSpectra12
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern260 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db29a6d360b45a00aa1c4c8088 f v) :
    Agrees v [7,4,3,1,13,12] := by
  have zero := diagonal real
  have h0 := row real (⟨2,4,5,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 0-v 2 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨2,4,5,8,1⟩ : Frame) (by decide)
  change v 4+v 0-v 5-v 0 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨2,4,5,8,5⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 3+v 0-v 2-v 1 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨4,8,5,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 5-v 2 = v 8+v 3-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (2:ℝ)*h2 + (-4:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (5:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (7:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (-7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-1:ℝ)*h2 + (2:ℝ)*h3 + (-7:ℝ)*h4

theorem pattern269 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4db6ba6d64b9490ec20a919088 f v) :
    Agrees v [9,3,12,4,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,2,5,1⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,4,2,5,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,4,2,5,6⟩ : Frame) (by decide)
  change v 3+v 5-v 5-v 5 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,4,2,5,8⟩ : Frame) (by decide)
  change v 4+v 5-v 3-v 5 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨3,5,7,8,6⟩ : Frame) (by decide)
  change v 3+v 5-v 1-v 5 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1
  · change ((9:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h1
  · change ((9:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (6:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h4

theorem pattern272 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6db2c565a9d5256a562b71a088 f v) :
    Agrees v [9,13,4,7,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,3,6,0⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 3 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨1,7,3,6,2⟩ : Frame) (by decide)
  change v 3+v 2-v 3-v 4 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨1,7,3,6,3⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨1,7,3,6,5⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 4 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨2,5,4,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 3 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-8:ℝ)*h1 + (-3:ℝ)*h2 + (5:ℝ)*h3 + (9:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-5:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (9:ℝ)*h2 + (-3:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (-1:ℝ)*h3

theorem pattern273 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x251a4d3698a2b2b34c8ac91a088 f v) :
    Agrees v [13,1,4,9,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨2,4,5,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 4 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨2,4,5,7,1⟩ : Frame) (by decide)
  change v 4+v 2-v 4-v 1 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨2,4,5,7,3⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 1 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨2,4,5,7,5⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨4,5,6,8,0⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 4 = v 8+v 5-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-10:ℝ)*h1 + (-1:ℝ)*h2 + (12:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (-4:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-12:ℝ)*h1 + (-9:ℝ)*h2 + (17:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-5:ℝ)*h1 + (6:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-4:ℝ)*h1 + (-3:ℝ)*h2 + (10:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern275 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8d272402d91d75aac30140c3088 f v) :
    Agrees v [1,9,7,3,4,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,5,7,1⟩ : Frame) (by decide)
  change v 0+v 4-v 0-v 0 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,2,5,7,3⟩ : Frame) (by decide)
  change v 2+v 5-v 4-v 5 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,2,5,7,5⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,2,5,7,6⟩ : Frame) (by decide)
  change v 0+v 5-v 4-v 2 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨0,4,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h1 + (-2:ℝ)*h2 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h2 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (-4:ℝ)*h4

theorem pattern277 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d66d75da0912b4cd01a303088 f v) :
    Agrees v [7,4,13,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 1-v 0-v 4 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 3+v 3-v 5-v 1 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨3,8,6,7,4⟩ : Frame) (by decide)
  change v 1+v 5-v 3-v 5 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨3,8,6,7,5⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 3 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨4,6,7,8,0⟩ : Frame) (by decide)
  change v 0+v 0-v 4-v 1 = v 8+v 3-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (5:ℝ)*h2 + (-4:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-4:ℝ)*h1 + (-10:ℝ)*h2 + (8:ℝ)*h3 + (-7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (2:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (5:ℝ)*h3 + (-7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (3:ℝ)*h2 + (-1:ℝ)*h3

theorem pattern282 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4aa295aa9465464b5485d90b088 f v) :
    Agrees v [13,4,1,9,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,3,2,8,0⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 4 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨1,3,2,8,2⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨1,3,2,8,4⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 2 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨1,3,2,8,6⟩ : Frame) (by decide)
  change v 4+v 2-v 1-v 2 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨4,6,5,8,0⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 4 = v 8+v 5-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (-1:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (12:ℝ)*h1 + (-10:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (17:ℝ)*h1 + (-12:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (10:ℝ)*h1 + (-4:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern283 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db4da89c4db6a349b804813088 f v) :
    Agrees v [7,9,3,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,6,1⟩ : Frame) (by decide)
  change v 0+v 4-v 0-v 3 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,2,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,6,4⟩ : Frame) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨1,8,6,7,0⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 0 = v 8+v 2-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (8:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (5:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3

end Erdos132.NineRationalSpectra12
#print axioms Erdos132.NineRationalSpectra12.pattern260
#print axioms Erdos132.NineRationalSpectra12.pattern269
#print axioms Erdos132.NineRationalSpectra12.pattern272
#print axioms Erdos132.NineRationalSpectra12.pattern273
#print axioms Erdos132.NineRationalSpectra12.pattern275
#print axioms Erdos132.NineRationalSpectra12.pattern277
#print axioms Erdos132.NineRationalSpectra12.pattern282
#print axioms Erdos132.NineRationalSpectra12.pattern283
