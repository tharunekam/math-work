import NineRhombus

namespace Erdos132.NineRationalSpectra27
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern545 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da69a29148a4b70369560c688 f v) :
    Agrees v [4,3,13,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,2,6,1⟩ : Frame) (by decide)
  change v 0+v 3-v 5-v 3 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,5,2,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,5,2,6,3⟩ : Frame) (by decide)
  change v 2+v 5-v 3-v 0 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,5,2,6,8⟩ : Frame) (by decide)
  change v 3+v 5-v 0-v 5 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨3,7,5,8,0⟩ : Frame) (by decide)
  change v 2+v 0-v 4-v 3 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-9:ℝ)*h1 + (7:ℝ)*h2 + (4:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (1:ℝ)*h2 + (4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h4

theorem pattern547 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da28a69028a6c84582480c688 f v) :
    Agrees v [3,4,13,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨0,4,1,7,2⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 5 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨0,4,1,7,3⟩ : Frame) (by decide)
  change v 2+v 5-v 4-v 1 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨0,4,1,7,8⟩ : Frame) (by decide)
  change v 4+v 5-v 1-v 5 = v 8+v 3-v 0-v 0 at h3
  have h4 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 0 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (5:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h4

theorem pattern548 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x75b61d00374ba5d22b34404c688 f v) :
    Agrees v [4,7,12,1,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,1,8,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨0,3,1,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 3 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,3,1,8,4⟩ : Frame) (by decide)
  change v 3+v 1-v 5-v 3 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨0,3,1,8,5⟩ : Frame) (by decide)
  change v 4+v 5-v 1-v 3 = v 8+v 2-v 0-v 0 at h3
  have h4 := row real (⟨1,2,4,7,4⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (7:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-3:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4

theorem pattern552 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6dd6dd45aa5a7598ab70aa8c688 f v) :
    Agrees v [13,7,4,1,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,5,6,0⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 1 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨1,7,5,6,2⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 5 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨1,7,5,6,4⟩ : Frame) (by decide)
  change v 4+v 5-v 1-v 2 = v 8+v 5-v 3-v 3 at h2
  have h3 := row real (⟨1,7,5,6,5⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 5-v 3-v 3 at h3
  have h4 := row real (⟨2,6,5,7,0⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 2 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-2:ℝ)*h1 + (-8:ℝ)*h2 + (12:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-3:ℝ)*h1 + (-12:ℝ)*h2 + (18:ℝ)*h3 + (-8:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-4:ℝ)*h1 + (-3:ℝ)*h2 + (11:ℝ)*h3 + (-2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (8:ℝ)*h3 + (-5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-12:ℝ)*h1 + (-9:ℝ)*h2 + (20:ℝ)*h3 + (-6:ℝ)*h4

theorem pattern553 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49229528a562469a6549ca8c688 f v) :
    Agrees v [13,3,1,9,7,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,2,6,1⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 5 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,4,2,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,4,2,6,3⟩ : Frame) (by decide)
  change v 2+v 4-v 5-v 2 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨0,4,2,6,7⟩ : Frame) (by decide)
  change v 2+v 5-v 2-v 2 = v 8+v 3-v 1-v 1 at h3
  have h4 := row real (⟨0,6,3,7,1⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 4 = v 8+v 1-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (10:ℝ)*h1 + (-3:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (12:ℝ)*h1 + (-1:ℝ)*h2 + (-10:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (17:ℝ)*h1 + (-9:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (6:ℝ)*h2 + (-5:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4

theorem pattern556 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x492a92a61b04a4440c70a10c688 f v) :
    Agrees v [9,4,1,13,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨4,6,7,8,0⟩ : Frame) (by decide)
  change v 3+v 1-v 4-v 0 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨4,6,7,8,1⟩ : Frame) (by decide)
  change v 4+v 4-v 1-v 0 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨4,6,7,8,2⟩ : Frame) (by decide)
  change v 4+v 1-v 5-v 4 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨4,6,7,8,3⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 5-v 2-v 2 at h3
  have h4 := row real (⟨4,6,7,8,7⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-3:ℝ)*h2 + (-8:ℝ)*h3 + (10:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-3:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (5:ℝ)*h1 + (-3:ℝ)*h2 + (1:ℝ)*h3 + (-8:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-3:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-9:ℝ)*h2 + (-6:ℝ)*h3 + (12:ℝ)*h4

theorem pattern558 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xd911805864486342470c688 f v) :
    Agrees v [1,4,9,3,7] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,8,1⟩ : Frame) (by decide)
  change v 0+v 4-v 0-v 1 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,3,4,8,2⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 0 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,3,4,8,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨2,7,5,8,0⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 3 = v 8+v 3-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-4:ℝ)*h2 + (-3:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-4:ℝ)*h2 + (-2:ℝ)*h3

theorem pattern560 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92152435192c451aa1a5354c688 f v) :
    Agrees v [12,3,4,9,1,7] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,8,2⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 4 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,3,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,1,3,8,5⟩ : Frame) (by decide)
  change v 4+v 5-v 4-v 1 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨0,1,3,8,6⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 4 = v 8+v 0-v 2-v 2 at h3
  have h4 := row real (⟨0,4,2,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-6:ℝ)*h1 + (6:ℝ)*h2 + (-3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1
  · change ((12:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (18:ℝ)*h0 + (-18:ℝ)*h1 + (18:ℝ)*h2 + (-9:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (-9:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((7:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-14:ℝ)*h1 + (18:ℝ)*h2 + (-3:ℝ)*h3 + (6:ℝ)*h4

end Erdos132.NineRationalSpectra27
#print axioms Erdos132.NineRationalSpectra27.pattern545
#print axioms Erdos132.NineRationalSpectra27.pattern547
#print axioms Erdos132.NineRationalSpectra27.pattern548
#print axioms Erdos132.NineRationalSpectra27.pattern552
#print axioms Erdos132.NineRationalSpectra27.pattern553
#print axioms Erdos132.NineRationalSpectra27.pattern556
#print axioms Erdos132.NineRationalSpectra27.pattern558
#print axioms Erdos132.NineRationalSpectra27.pattern560
