import NineRhombus

namespace Erdos132.NineRationalSpectra18
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern395 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24930c06121441061a5290a3488 f v) :
    Agrees v [4,1,7,9,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 0-v 4-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 5+v 0-v 2-v 3 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨3,8,6,7,2⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 2 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨3,8,6,7,4⟩ : Frame) (by decide)
  change v 2+v 1-v 0-v 4 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨3,8,6,7,6⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h3 + (-2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h2 + (4:ℝ)*h3 + (-6:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (4:ℝ)*h1 + (4:ℝ)*h2 + (8:ℝ)*h3 + (-10:ℝ)*h4

theorem pattern396 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d56d4695514e566a6a12e3488 f v) :
    Agrees v [12,4,3,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,8,3⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,8,4⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 5 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,2,8,5⟩ : Frame) (by decide)
  change v 3+v 3-v 4-v 5 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,6,3,4,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (12:ℝ)*h1 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-14:ℝ)*h0 + (24:ℝ)*h1 + (-21:ℝ)*h2 + (18:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-18:ℝ)*h0 + (36:ℝ)*h1 + (-27:ℝ)*h2 + (18:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (12:ℝ)*h1 + (-15:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4

theorem pattern399 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6da75bb6b6d3aa38eb895963488 f v) :
    Agrees v [12,9,4,1,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,4,2⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 3 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,3,4,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,1,3,4,5⟩ : Frame) (by decide)
  change v 3+v 4-v 3-v 5 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨0,1,3,4,7⟩ : Frame) (by decide)
  change v 5+v 5-v 3-v 3 = v 8+v 0-v 2-v 2 at h3
  have h4 := row real (⟨1,7,6,8,2⟩ : Frame) (by decide)
  change v 5+v 5-v 2-v 3 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (12:ℝ)*h0 + (-12:ℝ)*h1 + (12:ℝ)*h2 + (-3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1
  · change ((12:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (12:ℝ)*h2 + (3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h3 + (6:ℝ)*h4

theorem pattern400 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db8dc51a8dc6d009c00b880688 f v) :
    Agrees v [7,9,4,1,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,6,2,7,0⟩ : Frame) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨1,6,2,7,2⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨1,6,2,7,3⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 2 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨1,6,2,7,4⟩ : Frame) (by decide)
  change v 0+v 2-v 0-v 4 = v 8+v 4-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-4:ℝ)*h1 + (5:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (5:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (8:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3

theorem pattern401 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d36b34dac1ac02d03642c0688 f v) :
    Agrees v [7,3,9,4,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,8,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 3 = v 8+v 2-v 1-v 1 at h0
  have h1 := row real (⟨0,3,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 2-v 1-v 1 at h1
  have h2 := row real (⟨0,3,2,8,4⟩ : Frame) (by decide)
  change v 3+v 0-v 0-v 5 = v 8+v 2-v 1-v 1 at h2
  have h3 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 4+v 3-v 0-v 2 = v 8+v 1-v 5-v 5 at h3
  have h4 := row real (⟨3,8,6,7,4⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 3 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (5:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (8:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (-13:ℝ)*h2 + (7:ℝ)*h3 + (-9:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h4

theorem pattern402 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x2492cb4507030822d100b500688 f v) :
    Agrees v [7,1,4,3,9] := by
  have zero := diagonal real
  have h0 := row real (⟨4,7,5,8,0⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 2 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨4,7,5,8,1⟩ : Frame) (by decide)
  change v 0+v 2-v 0-v 3 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨4,7,5,8,3⟩ : Frame) (by decide)
  change v 0+v 0-v 4-v 2 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨4,7,5,8,5⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (-1:ℝ)*h2 + (5:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (-4:ℝ)*h2 + (6:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (-3:ℝ)*h2 + (8:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (3:ℝ)*h1 + (-2:ℝ)*h2 + (-4:ℝ)*h3

theorem pattern403 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x2492cba593431458e901bb00688 f v) :
    Agrees v [7,1,13,3,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,2,3,0⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 2 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨1,8,2,3,2⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 4 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨1,8,2,3,4⟩ : Frame) (by decide)
  change v 0+v 1-v 5-v 0 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨1,8,2,3,7⟩ : Frame) (by decide)
  change v 5+v 1-v 0-v 1 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 4 = v 8+v 3-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (5:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (2:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-4:ℝ)*h1 + (3:ℝ)*h2 + (9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (4:ℝ)*h3 + (1:ℝ)*h4

theorem pattern405 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6db2ca6c364a6830d143108688 f v) :
    Agrees v [7,4,12,9,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 3-v 5 = v 8+v 2-v 1-v 1 at h0
  have h1 := row real (⟨0,3,2,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 2-v 1-v 1 at h1
  have h2 := row real (⟨0,3,2,6,4⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 5 = v 8+v 2-v 1-v 1 at h2
  have h3 := row real (⟨0,3,2,6,5⟩ : Frame) (by decide)
  change v 0+v 5-v 5-v 4 = v 8+v 2-v 1-v 1 at h3
  have h4 := row real (⟨1,8,4,6,0⟩ : Frame) (by decide)
  change v 0+v 0-v 3-v 1 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (5:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (8:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (2:ℝ)*h2 + (3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3 + (3:ℝ)*h4

end Erdos132.NineRationalSpectra18
#print axioms Erdos132.NineRationalSpectra18.pattern395
#print axioms Erdos132.NineRationalSpectra18.pattern396
#print axioms Erdos132.NineRationalSpectra18.pattern399
#print axioms Erdos132.NineRationalSpectra18.pattern400
#print axioms Erdos132.NineRationalSpectra18.pattern401
#print axioms Erdos132.NineRationalSpectra18.pattern402
#print axioms Erdos132.NineRationalSpectra18.pattern403
#print axioms Erdos132.NineRationalSpectra18.pattern405
