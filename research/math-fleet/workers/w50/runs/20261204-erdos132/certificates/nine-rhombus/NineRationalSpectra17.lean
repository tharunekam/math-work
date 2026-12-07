import NineRhombus

namespace Erdos132.NineRationalSpectra17
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern373 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92486110c81404c40c4e208b488 f v) :
    Agrees v [4,3,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,2,6,1⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 4 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,5,2,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,5,2,6,4⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 0 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨1,7,3,6,0⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 1 = v 8+v 1-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h1 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h3

theorem pattern377 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x26964974965b46d4ca46cb0b488 f v) :
    Agrees v [13,1,7,3,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,4,7,0⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨1,8,4,7,2⟩ : Frame) (by decide)
  change v 4+v 3-v 5-v 2 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨1,8,4,7,3⟩ : Frame) (by decide)
  change v 5+v 1-v 3-v 1 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨1,8,4,7,4⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h3
  have h4 := row real (⟨1,8,4,7,5⟩ : Frame) (by decide)
  change v 2+v 1-v 5-v 3 = v 8+v 3-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h2 + (9:ℝ)*h3 + (-2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-7:ℝ)*h1 + (-1:ℝ)*h2 + (11:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (-6:ℝ)*h2 + (14:ℝ)*h3 + (-6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (4:ℝ)*h1 + (8:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-4:ℝ)*h1 + (5:ℝ)*h2 + (10:ℝ)*h3 + (-8:ℝ)*h4

theorem pattern380 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb48ac3b012016134a345221b488 f v) :
    Agrees v [3,4,1,7,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨1,2,3,5,0⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 3 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨1,2,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 0 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨1,2,3,5,4⟩ : Frame) (by decide)
  change v 1+v 3-v 0-v 4 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨1,2,3,5,6⟩ : Frame) (by decide)
  change v 3+v 0-v 1-v 3 = v 8+v 2-v 2-v 2 at h3
  have h4 := row real (⟨1,2,3,5,7⟩ : Frame) (by decide)
  change v 4+v 3-v 1-v 5 = v 8+v 2-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern385 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d38db8dc7137147194ca85b488 f v) :
    Agrees v [9,7,4,1,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,5,6,1⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 1 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨0,8,5,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 4 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,8,5,6,3⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 3 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨0,8,5,6,5⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (2:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-4:ℝ)*h1 + (1:ℝ)*h2 + (6:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h2 + (6:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (-6:ℝ)*h2 + (9:ℝ)*h3

theorem pattern390 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xaedb6c0e5ad56250c294c023488 f v) :
    Agrees v [7,13,9,3,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨3,5,6,7,0⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 0 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨3,5,6,7,1⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 0 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨3,5,6,7,2⟩ : Frame) (by decide)
  change v 0+v 4-v 0-v 3 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨3,5,6,7,6⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨5,7,6,8,2⟩ : Frame) (by decide)
  change v 4+v 3-v 0-v 5 = v 8+v 5-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (7:ℝ)*h1 + (1:ℝ)*h2 + (-10:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (5:ℝ)*h2 + (-8:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (2:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-2:ℝ)*h3 + (4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4

theorem pattern392 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x144b68114290715354463488 f v) :
    Agrees v [1,9,7,13,4,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,5,4,6,0⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 4 = v 8+v 1-v 5-v 5 at h0
  have h1 := row real (⟨1,5,4,6,2⟩ : Frame) (by decide)
  change v 4+v 2-v 0-v 2 = v 8+v 1-v 5-v 5 at h1
  have h2 := row real (⟨1,5,4,6,4⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 1-v 5-v 5 at h2
  have h3 := row real (⟨1,5,4,6,7⟩ : Frame) (by decide)
  change v 2+v 0-v 4-v 0 = v 8+v 1-v 5-v 5 at h3
  have h4 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 2-v 4-v 1 = v 8+v 5-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-7:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-6:ℝ)*h2 + (5:ℝ)*h3 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (6:ℝ)*h1 + (-12:ℝ)*h2 + (9:ℝ)*h3 + (-4:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-3:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern393 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x91c11c0a37108ac41b5280a3488 f v) :
    Agrees v [4,12,7,3,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 4 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,2,1,8,4⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,2,1,8,5⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 4 = v 8+v 1-v 0-v 0 at h3
  have h4 := row real (⟨1,3,6,7,4⟩ : Frame) (by decide)
  change v 4+v 2-v 0-v 4 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-1:ℝ)*h1 + (5:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-3:ℝ)*h1 + (3:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (7:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4

theorem pattern394 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db8dc12241c610a2a9190a3488 f v) :
    Agrees v [4,13,7,1,3,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,4,5,0⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 3 = v 8+v 5-v 4-v 4 at h0
  have h1 := row real (⟨1,7,4,5,2⟩ : Frame) (by decide)
  change v 1+v 3-v 0-v 2 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,7,4,5,3⟩ : Frame) (by decide)
  change v 3+v 2-v 3-v 0 = v 8+v 5-v 4-v 4 at h2
  have h3 := row real (⟨1,7,4,5,4⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨5,7,6,8,0⟩ : Frame) (by decide)
  change v 3+v 2-v 4-v 0 = v 8+v 4-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (4:ℝ)*h1 + (7:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (5:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (1:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h2 + (2:ℝ)*h3 + (-3:ℝ)*h4

end Erdos132.NineRationalSpectra17
#print axioms Erdos132.NineRationalSpectra17.pattern373
#print axioms Erdos132.NineRationalSpectra17.pattern377
#print axioms Erdos132.NineRationalSpectra17.pattern380
#print axioms Erdos132.NineRationalSpectra17.pattern385
#print axioms Erdos132.NineRationalSpectra17.pattern390
#print axioms Erdos132.NineRationalSpectra17.pattern392
#print axioms Erdos132.NineRationalSpectra17.pattern393
#print axioms Erdos132.NineRationalSpectra17.pattern394
