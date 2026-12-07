import NineRhombus

namespace Erdos132.NineRationalSpectra10
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern224 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6bb6baaa72aaec36b49b91a448 f v) :
    Agrees v [12,9,4,3,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,5,2⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 5 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,1,4,5,6⟩ : Frame) (by decide)
  change v 3+v 3-v 5-v 5 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨0,1,4,5,7⟩ : Frame) (by decide)
  change v 4+v 5-v 3-v 5 = v 8+v 0-v 2-v 2 at h3
  have h4 := row real (⟨1,6,2,3,2⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 1 = v 8+v 3-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (18:ℝ)*h0 + (-18:ℝ)*h1 + (-9:ℝ)*h2 + (18:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1
  · change ((12:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-6:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-14:ℝ)*h1 + (-3:ℝ)*h2 + (18:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-2:ℝ)*h1 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4

theorem pattern226 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92c32186436486535c252b1a448 f v) :
    Agrees v [16,3,7,9,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,2,3,1⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 2 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,6,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,6,2,3,4⟩ : Frame) (by decide)
  change v 2+v 4-v 5-v 4 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨0,6,2,3,7⟩ : Frame) (by decide)
  change v 4+v 5-v 4-v 4 = v 8+v 3-v 1-v 1 at h3
  have h4 := row real (⟨2,3,7,8,1⟩ : Frame) (by decide)
  change v 2+v 2-v 3-v 5 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((16:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (13:ℝ)*h1 + (-4:ℝ)*h2 + (-5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (23:ℝ)*h1 + (-12:ℝ)*h2 + (-15:ℝ)*h3 + (-3:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (15:ℝ)*h1 + (-12:ℝ)*h2 + (-7:ℝ)*h3 + (5:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (12:ℝ)*h1 + (-16:ℝ)*h2 + (4:ℝ)*h3 + (4:ℝ)*h4

theorem pattern228 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4927129206844832c84158c3448 f v) :
    Agrees v [7,9,1,4,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 3 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 5+v 3-v 0-v 1 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨2,8,6,7,4⟩ : Frame) (by decide)
  change v 3+v 2-v 4-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨2,8,6,7,5⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 3 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨2,8,6,7,6⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (5:ℝ)*h2 + (-2:ℝ)*h3 + (-6:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-4:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-3:ℝ)*h3 + (5:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (7:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3 + (-11:ℝ)*h4

theorem pattern231 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d16d12882872b928619703448 f v) :
    Agrees v [3,13,9,7,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨0,4,1,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 4 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,4,1,6,3⟩ : Frame) (by decide)
  change v 1+v 5-v 3-v 4 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨0,4,1,6,5⟩ : Frame) (by decide)
  change v 3+v 4-v 3-v 5 = v 8+v 2-v 0-v 0 at h3
  have h4 := row real (⟨3,7,4,8,0⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 3 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (3:ℝ)*h1 + (2:ℝ)*h2 + (4:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4

theorem pattern233 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4a20a205488c08422429a08b448 f v) :
    Agrees v [4,7,1,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,3,6,7,0⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 2 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨1,3,6,7,2⟩ : Frame) (by decide)
  change v 2+v 1-v 2-v 0 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨1,3,6,7,6⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨3,6,5,8,0⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 0 = v 8+v 4-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3

theorem pattern237 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49269569275ba952d5254b0b448 f v) :
    Agrees v [13,7,1,3,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,3,7,0⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨1,8,3,7,2⟩ : Frame) (by decide)
  change v 4+v 3-v 1-v 5 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨1,8,3,7,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨1,8,3,7,4⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 5 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨1,8,3,7,6⟩ : Frame) (by decide)
  change v 5+v 2-v 3-v 2 = v 8+v 3-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-7:ℝ)*h1 + (11:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (9:ℝ)*h2 + (-2:ℝ)*h3 + (-2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (14:ℝ)*h2 + (-6:ℝ)*h3 + (-6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (4:ℝ)*h1 + (3:ℝ)*h2 + (-5:ℝ)*h3 + (8:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-4:ℝ)*h1 + (10:ℝ)*h2 + (-8:ℝ)*h3 + (5:ℝ)*h4

theorem pattern238 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb45b6d4056a856b21d4e00d3448 f v) :
    Agrees v [3,9,4,7,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,8,3⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,2,1,8,4⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 5 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,2,1,8,5⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 5 = v 8+v 1-v 0-v 0 at h3
  have h4 := row real (⟨2,8,5,6,4⟩ : Frame) (by decide)
  change v 3+v 5-v 0-v 2 = v 8+v 0-v 5-v 5 at h4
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
  · change ((3:ℤ):ℝ)*v 4 = ((12:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h3 + (1:ℝ)*h4

theorem pattern241 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6cbb1ca6b25d2d95134c98d3448 f v) :
    Agrees v [20,8,12,2,5,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 2 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,3,4⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 3 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,3,8⟩ : Frame) (by decide)
  change v 4+v 4-v 5-v 5 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,8,5,7,1⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 2 = v 8+v 4-v 3-v 3 at h3
  have h4 := row real (⟨0,8,5,7,4⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 4 = v 8+v 4-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((20:ℤ):ℝ)*v 1 = ((8:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h1
  · change ((20:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (16:ℝ)*h1
  · change ((20:ℤ):ℝ)*v 3 = ((2:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (16:ℝ)*h1 + (10:ℝ)*h3
  · change ((20:ℤ):ℝ)*v 4 = ((5:ℤ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (30:ℝ)*h1 + (15:ℝ)*h3 + (-10:ℝ)*h4
  · change ((20:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (34:ℝ)*h1 + (-10:ℝ)*h2 + (15:ℝ)*h3 + (-10:ℝ)*h4

end Erdos132.NineRationalSpectra10
#print axioms Erdos132.NineRationalSpectra10.pattern224
#print axioms Erdos132.NineRationalSpectra10.pattern226
#print axioms Erdos132.NineRationalSpectra10.pattern228
#print axioms Erdos132.NineRationalSpectra10.pattern231
#print axioms Erdos132.NineRationalSpectra10.pattern233
#print axioms Erdos132.NineRationalSpectra10.pattern237
#print axioms Erdos132.NineRationalSpectra10.pattern238
#print axioms Erdos132.NineRationalSpectra10.pattern241
