import NineRhombus

namespace Erdos132.NineRationalSpectra24
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern507 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9144a48d330b26588c6e950b688 f v) :
    Agrees v [12,7,3,4,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,5,2⟩ : Frame) (by decide)
  change v 1+v 1-v 5-v 4 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,1,4,5,3⟩ : Frame) (by decide)
  change v 2+v 5-v 1-v 4 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,1,4,5,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,1,4,5,6⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 2 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨4,8,6,7,3⟩ : Frame) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 4-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (-8:ℝ)*h2 + (9:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h2
  · change ((12:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (9:ℝ)*h1 + (-12:ℝ)*h2 + (15:ℝ)*h3 + (6:ℝ)*h4

theorem pattern509 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x1d1050c512b0448ec14b90b688 f v) :
    Agrees v [1,9,13,4,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,3,4,7,0⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 4 = v 8+v 1-v 5-v 5 at h0
  have h1 := row real (⟨1,3,4,7,2⟩ : Frame) (by decide)
  change v 3+v 4-v 4-v 0 = v 8+v 1-v 5-v 5 at h1
  have h2 := row real (⟨1,3,4,7,4⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 1-v 5-v 5 at h2
  have h3 := row real (⟨1,3,4,7,5⟩ : Frame) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 5-v 5 at h3
  have h4 := row real (⟨3,4,6,8,0⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 4 = v 8+v 5-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (6:ℝ)*h1 + (-7:ℝ)*h2 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (10:ℝ)*h1 + (-12:ℝ)*h2 + (1:ℝ)*h3 + (-4:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (5:ℝ)*h1 + (-6:ℝ)*h2 + (1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h4

theorem pattern510 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x502080420880480723813688 f v) :
    Agrees v [1,9,3,7,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,6,1⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,2,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,6,7⟩ : Frame) (by decide)
  change v 0+v 4-v 0-v 0 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,6,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-3:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3

theorem pattern512 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9244209205006e282469d113688 f v) :
    Agrees v [3,9,4,7,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,6,7,0⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 4 = v 8+v 0-v 4-v 4 at h0
  have h1 := row real (⟨1,8,6,7,2⟩ : Frame) (by decide)
  change v 5+v 0-v 3-v 3 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨1,8,6,7,3⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 0 = v 8+v 0-v 4-v 4 at h2
  have h3 := row real (⟨1,8,6,7,4⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 0 = v 8+v 0-v 4-v 4 at h3
  have h4 := row real (⟨2,8,3,5,0⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 3 = v 8+v 0-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (3:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (3:ℝ)*h2 + (-2:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (3:ℝ)*h1 + (6:ℝ)*h2 + (-6:ℝ)*h3

theorem pattern513 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x76ab6aaec52caac12a6cab13688 f v) :
    Agrees v [12,9,3,4,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,5,2⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 5 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,1,4,5,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,1,4,5,6⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 5 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,1,4,5,7⟩ : Frame) (by decide)
  change v 4+v 5-v 2-v 5 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨2,6,5,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 4 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-12:ℝ)*h1 + (3:ℝ)*h2 + (12:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (9:ℝ)*h2 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1
  · change ((12:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-8:ℝ)*h1 + (9:ℝ)*h2 + (12:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (4:ℝ)*h1 + (3:ℝ)*h2 + (6:ℝ)*h4

theorem pattern514 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4940928d082321561c46205b688 f v) :
    Agrees v [4,9,1,7,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,3,6,0⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 3 = v 8+v 1-v 4-v 4 at h0
  have h1 := row real (⟨1,4,3,6,2⟩ : Frame) (by decide)
  change v 2+v 5-v 3-v 0 = v 8+v 1-v 4-v 4 at h1
  have h2 := row real (⟨1,4,3,6,3⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 1-v 4-v 4 at h2
  have h3 := row real (⟨1,4,3,6,5⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 2 = v 8+v 1-v 4-v 4 at h3
  have h4 := row real (⟨4,6,7,8,0⟩ : Frame) (by decide)
  change v 3+v 3-v 1-v 0 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-1:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (4:ℝ)*h1 + (-9:ℝ)*h2 + (10:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern515 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9219222d432c29c65ab0245b688 f v) :
    Agrees v [13,3,4,7,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨3,6,5,7,0⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 1 = v 8+v 1-v 4-v 4 at h0
  have h1 := row real (⟨3,6,5,7,1⟩ : Frame) (by decide)
  change v 0+v 2-v 5-v 3 = v 8+v 1-v 4-v 4 at h1
  have h2 := row real (⟨3,6,5,7,4⟩ : Frame) (by decide)
  change v 5+v 1-v 3-v 2 = v 8+v 1-v 4-v 4 at h2
  have h3 := row real (⟨3,6,5,7,5⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 1-v 4-v 4 at h3
  have h4 := row real (⟨5,8,6,7,2⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 1 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (14:ℝ)*h3 + (-6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (10:ℝ)*h3 + (-8:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (-7:ℝ)*h2 + (11:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (9:ℝ)*h3 + (-2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (-9:ℝ)*h1 + (4:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4

theorem pattern518 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6ab6a0c555d09d883958623688 f v) :
    Agrees v [4,12,3,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,7,3⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 5 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,2,1,7,4⟩ : Frame) (by decide)
  change v 3+v 5-v 5-v 2 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,2,1,7,5⟩ : Frame) (by decide)
  change v 3+v 3-v 4-v 5 = v 8+v 1-v 0-v 0 at h3
  have h4 := row real (⟨3,6,5,7,0⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4

end Erdos132.NineRationalSpectra24
#print axioms Erdos132.NineRationalSpectra24.pattern507
#print axioms Erdos132.NineRationalSpectra24.pattern509
#print axioms Erdos132.NineRationalSpectra24.pattern510
#print axioms Erdos132.NineRationalSpectra24.pattern512
#print axioms Erdos132.NineRationalSpectra24.pattern513
#print axioms Erdos132.NineRationalSpectra24.pattern514
#print axioms Erdos132.NineRationalSpectra24.pattern515
#print axioms Erdos132.NineRationalSpectra24.pattern518
