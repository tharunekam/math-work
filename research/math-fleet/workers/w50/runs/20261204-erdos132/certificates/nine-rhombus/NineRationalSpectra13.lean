import NineRhombus

namespace Erdos132.NineRationalSpectra13
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern284 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4174d7080482d349c412653088 f v) :
    Agrees v [4,3,1,7,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨1,2,3,5,0⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 3 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨1,2,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 1 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨1,2,3,5,4⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 4 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨1,2,3,5,6⟩ : Frame) (by decide)
  change v 4+v 3-v 0-v 5 = v 8+v 2-v 2-v 2 at h3
  have h4 := row real (⟨1,2,3,5,7⟩ : Frame) (by decide)
  change v 3+v 1-v 0-v 3 = v 8+v 2-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (1:ℝ)*h1 + (-4:ℝ)*h2 + (-4:ℝ)*h3 + (5:ℝ)*h4

theorem pattern290 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4934935046824e4b030ada23088 f v) :
    Agrees v [7,13,1,3,4,9] := by
  have zero := diagonal real
  have h0 := row real (⟨2,6,7,8,0⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 5 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨2,6,7,8,1⟩ : Frame) (by decide)
  change v 5+v 3-v 0-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨2,6,7,8,4⟩ : Frame) (by decide)
  change v 4+v 2-v 3-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨2,6,7,8,7⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨4,7,6,8,0⟩ : Frame) (by decide)
  change v 0+v 0-v 4-v 5 = v 8+v 3-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (8:ℝ)*h1 + (2:ℝ)*h2 + (-12:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-2:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-6:ℝ)*h2 + (8:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1 + (-1:ℝ)*h2 + (6:ℝ)*h3 + (-4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (3:ℝ)*h2 + (-4:ℝ)*h3 + (-2:ℝ)*h4

theorem pattern291 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6db2ca6c364345129a0b063088 f v) :
    Agrees v [7,4,13,9,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,5,7,0⟩ : Frame) (by decide)
  change v 0+v 0-v 3-v 1 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨1,8,5,7,2⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 1 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨1,8,5,7,3⟩ : Frame) (by decide)
  change v 1+v 5-v 5-v 4 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨1,8,5,7,4⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨3,7,5,8,0⟩ : Frame) (by decide)
  change v 2+v 1-v 3-v 0 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (5:ℝ)*h2 + (-6:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (-4:ℝ)*h1 + (-10:ℝ)*h2 + (12:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (5:ℝ)*h1 + (2:ℝ)*h2 + (-8:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h1 + (3:ℝ)*h2 + (-5:ℝ)*h3

theorem pattern294 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6da8db4626cb8a231a2a5363088 f v) :
    Agrees v [13,7,3,1,4,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,2,4,6,0⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 4 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨1,2,4,6,3⟩ : Frame) (by decide)
  change v 4+v 1-v 1-v 3 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨1,2,4,6,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨4,6,7,8,0⟩ : Frame) (by decide)
  change v 0+v 4-v 5-v 1 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨4,6,7,8,3⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 4 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (13:ℝ)*h1 + (-3:ℝ)*h2 + (-7:ℝ)*h3 + (9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (8:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (7:ℝ)*h2 + (-1:ℝ)*h3 + (5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (13:ℝ)*h1 + (2:ℝ)*h2 + (-4:ℝ)*h3 + (7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-15:ℝ)*h0 + (11:ℝ)*h2 + (-9:ℝ)*h3 + (6:ℝ)*h4

theorem pattern295 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db75d693b62ae552a81d563088 f v) :
    Agrees v [9,12,4,1,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,8,1⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 4 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,2,3,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,8,5⟩ : Frame) (by decide)
  change v 3+v 4-v 5-v 3 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,2,3,8,7⟩ : Frame) (by decide)
  change v 5+v 5-v 3-v 3 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨1,4,2,7,0⟩ : Frame) (by decide)
  change v 0+v 0-v 1-v 5 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (5:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (8:ℝ)*h1 + (-5:ℝ)*h2 + (-2:ℝ)*h3 + (4:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (4:ℝ)*h3 + (1:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4

theorem pattern296 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24934d64bb4b36c0e9823963088 f v) :
    Agrees v [9,1,13,4,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨2,3,5,6,0⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 4 = v 8+v 0-v 5-v 5 at h0
  have h1 := row real (⟨2,3,5,6,1⟩ : Frame) (by decide)
  change v 3+v 4-v 4-v 1 = v 8+v 0-v 5-v 5 at h1
  have h2 := row real (⟨2,3,5,6,4⟩ : Frame) (by decide)
  change v 4+v 1-v 1-v 3 = v 8+v 0-v 5-v 5 at h2
  have h3 := row real (⟨2,3,5,6,5⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h3
  have h4 := row real (⟨3,5,4,8,0⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 4 = v 8+v 5-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (7:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (12:ℝ)*h1 + (9:ℝ)*h2 + (-17:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (1:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (9:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h3

theorem pattern297 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6dd61badd70316575ba04963088 f v) :
    Agrees v [4,13,12,1,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,1,4,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨0,3,1,4,2⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 5 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,3,1,4,5⟩ : Frame) (by decide)
  change v 3+v 4-v 5-v 3 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨0,3,1,4,7⟩ : Frame) (by decide)
  change v 5+v 5-v 3-v 3 = v 8+v 2-v 0-v 0 at h3
  have h4 := row real (⟨1,8,6,7,2⟩ : Frame) (by decide)
  change v 4+v 3-v 5-v 0 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (4:ℝ)*h1 + (2:ℝ)*h2 + (5:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0
  · change ((4:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4

theorem pattern298 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24984b8498e3865acca23b63088 f v) :
    Agrees v [9,1,12,4,3,7] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,3,6,0⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 4 = v 8+v 0-v 4-v 4 at h0
  have h1 := row real (⟨1,4,3,6,2⟩ : Frame) (by decide)
  change v 3+v 5-v 5-v 1 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨1,4,3,6,3⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 0-v 4-v 4 at h2
  have h3 := row real (⟨1,4,3,6,5⟩ : Frame) (by decide)
  change v 5+v 1-v 3-v 1 = v 8+v 0-v 4-v 4 at h3
  have h4 := row real (⟨3,6,7,8,2⟩ : Frame) (by decide)
  change v 5+v 1-v 4-v 3 = v 8+v 4-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h2 + (-3:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h2
  · change ((9:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h1 + (-2:ℝ)*h2 + (-3:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2
  · change ((9:ℤ):ℝ)*v 5 = ((7:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h1 + (-8:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4

end Erdos132.NineRationalSpectra13
#print axioms Erdos132.NineRationalSpectra13.pattern284
#print axioms Erdos132.NineRationalSpectra13.pattern290
#print axioms Erdos132.NineRationalSpectra13.pattern291
#print axioms Erdos132.NineRationalSpectra13.pattern294
#print axioms Erdos132.NineRationalSpectra13.pattern295
#print axioms Erdos132.NineRationalSpectra13.pattern296
#print axioms Erdos132.NineRationalSpectra13.pattern297
#print axioms Erdos132.NineRationalSpectra13.pattern298
