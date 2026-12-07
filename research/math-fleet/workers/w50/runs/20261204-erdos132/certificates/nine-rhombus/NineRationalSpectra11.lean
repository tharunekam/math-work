import NineRhombus

namespace Erdos132.NineRationalSpectra11
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern243 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6dba5b259adb2dd25b555b13448 f v) :
    Agrees v [13,3,7,1,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,2,3,1⟩ : Frame) (by decide)
  change v 0+v 3-v 5-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,7,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,7,2,3,4⟩ : Frame) (by decide)
  change v 2+v 3-v 5-v 3 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,7,2,3,5⟩ : Frame) (by decide)
  change v 3+v 5-v 3-v 3 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨1,8,6,7,0⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 1-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (10:ℝ)*h1 + (-3:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (6:ℝ)*h2 + (-5:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (12:ℝ)*h1 + (-1:ℝ)*h2 + (-10:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (17:ℝ)*h1 + (-9:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4

theorem pattern244 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da95a2a15d5404c294b81b448 f v) :
    Agrees v [4,13,3,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 4 = v 8+v 2-v 5-v 5 at h0
  have h1 := row real (⟨2,7,6,8,1⟩ : Frame) (by decide)
  change v 3+v 0-v 2-v 3 = v 8+v 2-v 5-v 5 at h1
  have h2 := row real (⟨2,7,6,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 0-v 5 = v 8+v 2-v 5-v 5 at h2
  have h3 := row real (⟨3,7,5,8,4⟩ : Frame) (by decide)
  change v 3+v 5-v 0-v 2 = v 8+v 2-v 5-v 5 at h3
  have h4 := row real (⟨4,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-15:ℝ)*h1 + (-10:ℝ)*h2 + (8:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (2:ℝ)*h2
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (-2:ℝ)*h2 + (4:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (-6:ℝ)*h2 + (4:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (2:ℝ)*h2

theorem pattern245 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9218dc3218932a3b5a30285b448 f v) :
    Agrees v [13,3,7,4,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,2,3,1⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,7,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,7,2,3,4⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 2 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨3,7,6,8,1⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 5 = v 8+v 1-v 4-v 4 at h3
  have h4 := row real (⟨3,7,6,8,4⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 3 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (7:ℝ)*h1 + (-13:ℝ)*h2 + (-7:ℝ)*h3 + (9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (11:ℝ)*h0 + (4:ℝ)*h1 + (-13:ℝ)*h2 + (-4:ℝ)*h3 + (7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h3 + (5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (-4:ℝ)*h1 + (-9:ℝ)*h3 + (6:ℝ)*h4

theorem pattern247 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4a22923148924a431a4c989b448 f v) :
    Agrees v [12,4,1,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,3,4⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 2 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,3,8⟩ : Frame) (by decide)
  change v 4+v 4-v 2-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,8,4,7,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h2 + (6:ℝ)*h3
  · change ((12:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-14:ℝ)*h0 + (12:ℝ)*h1 + (9:ℝ)*h2 + (6:ℝ)*h3
  · change ((12:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (9:ℝ)*h2 + (6:ℝ)*h3

theorem pattern251 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d4ed56aa9ab43680adc023448 f v) :
    Agrees v [7,13,3,4,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨1,2,3,4,0⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 2 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨1,2,3,4,3⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨1,2,3,4,8⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 5 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 0 = v 8+v 2-v 5-v 5 at h3
  have h4 := row real (⟨2,8,6,7,5⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 2 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-8:ℝ)*h2 + (7:ℝ)*h3 + (-10:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (5:ℝ)*h1 + (-3:ℝ)*h2 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (8:ℝ)*h1 + (-9:ℝ)*h2 + (-6:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (3:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h4

theorem pattern252 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d86930d87240932c2505423448 f v) :
    Agrees v [3,9,4,1,7,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,3,1,7,2⟩ : Frame) (by decide)
  change v 1+v 1-v 5-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,3,1,7,4⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,3,1,7,5⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 3 = v 8+v 1-v 0-v 0 at h3
  have h4 := row real (⟨1,2,5,6,4⟩ : Frame) (by decide)
  change v 4+v 3-v 3-v 0 = v 8+v 5-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1

theorem pattern256 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x492514554aa44ad3614e1a63448 f v) :
    Agrees v [16,7,1,9,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,3,7,0⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 1 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨1,4,3,7,2⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 2 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨1,4,3,7,3⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨1,4,3,7,6⟩ : Frame) (by decide)
  change v 1+v 2-v 5-v 2 = v 8+v 3-v 4-v 4 at h3
  have h4 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 1 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((16:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h3 + (3:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (10:ℝ)*h2 + (-2:ℝ)*h3 + (5:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-15:ℝ)*h1 + (26:ℝ)*h2 + (-18:ℝ)*h3 + (-3:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (14:ℝ)*h2 + (-6:ℝ)*h3 + (-1:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (4:ℝ)*h1 + (8:ℝ)*h2 + (-8:ℝ)*h3 + (4:ℝ)*h4

theorem pattern258 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49252255456c5542a5465363448 f v) :
    Agrees v [13,7,1,9,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,5,8,0⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 1 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨1,7,5,8,2⟩ : Frame) (by decide)
  change v 5+v 2-v 2-v 4 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨1,7,5,8,3⟩ : Frame) (by decide)
  change v 4+v 4-v 5-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨1,7,5,8,4⟩ : Frame) (by decide)
  change v 1+v 2-v 5-v 4 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (10:ℝ)*h1 + (4:ℝ)*h2 + (-8:ℝ)*h3 + (7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (7:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (11:ℝ)*h1 + (7:ℝ)*h2 + (-1:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (8:ℝ)*h1 + (11:ℝ)*h2 + (-9:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (15:ℝ)*h1 + (6:ℝ)*h2 + (-12:ℝ)*h3 + (4:ℝ)*h4

end Erdos132.NineRationalSpectra11
#print axioms Erdos132.NineRationalSpectra11.pattern243
#print axioms Erdos132.NineRationalSpectra11.pattern244
#print axioms Erdos132.NineRationalSpectra11.pattern245
#print axioms Erdos132.NineRationalSpectra11.pattern247
#print axioms Erdos132.NineRationalSpectra11.pattern251
#print axioms Erdos132.NineRationalSpectra11.pattern252
#print axioms Erdos132.NineRationalSpectra11.pattern256
#print axioms Erdos132.NineRationalSpectra11.pattern258
