import NineRhombus

namespace Erdos132.NineRationalSpectra25
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern519 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da05ae876515b10394a823688 f v) :
    Agrees v [3,12,9,4,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,4,5,1⟩ : Frame) (by decide)
  change v 0+v 2-v 5-v 4 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,2,4,5,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,2,4,5,6⟩ : Frame) (by decide)
  change v 4+v 5-v 5-v 0 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨0,2,4,5,7⟩ : Frame) (by decide)
  change v 0+v 0-v 5-v 5 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨2,7,6,8,1⟩ : Frame) (by decide)
  change v 2+v 0-v 3-v 4 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h3 + (-6:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-3:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h4

theorem pattern523 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9242a432230991a69d8482a3688 f v) :
    Agrees v [13,3,4,7,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,6,3,4,0⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 3 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨1,6,3,4,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨1,6,3,4,5⟩ : Frame) (by decide)
  change v 4+v 2-v 4-v 4 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨1,6,3,4,7⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 4 = v 8+v 5-v 1-v 1 at h3
  have h4 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 0+v 2-v 5-v 3 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (10:ℝ)*h1 + (-4:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (-1:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (12:ℝ)*h1 + (-10:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (17:ℝ)*h1 + (-12:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern524 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9248943228598947118532a3688 f v) :
    Agrees v [9,4,3,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,7,2⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 4 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,3,7,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,1,3,7,5⟩ : Frame) (by decide)
  change v 3+v 4-v 1-v 4 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨1,7,5,8,2⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 1 = v 8+v 2-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-2:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1
  · change ((9:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-8:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h3

theorem pattern526 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa20d40c2103a224e34e3688 f v) :
    Agrees v [1,12,3,7,4,9] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 3 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨2,8,5,7,1⟩ : Frame) (by decide)
  change v 3+v 0-v 2-v 4 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨2,8,5,7,3⟩ : Frame) (by decide)
  change v 5+v 2-v 3-v 4 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨2,8,5,7,4⟩ : Frame) (by decide)
  change v 3+v 4-v 3-v 2 = v 8+v 2-v 0-v 0 at h3
  have h4 := row real (⟨2,8,5,7,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h3 + (-8:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h2 + (2:ℝ)*h3 + (-6:ℝ)*h4

theorem pattern531 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4a24125105244d061ab21163688 f v) :
    Agrees v [4,13,1,7,3,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,5,3,4,0⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 3 = v 8+v 5-v 4-v 4 at h0
  have h1 := row real (⟨1,5,3,4,2⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 0 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,5,3,4,3⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h2
  have h3 := row real (⟨1,5,3,4,7⟩ : Frame) (by decide)
  change v 3+v 2-v 0-v 2 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 5 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (7:ℝ)*h1 + (-9:ℝ)*h2 + (4:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4

theorem pattern532 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb5db6d2e9ad96ec865699363688 f v) :
    Agrees v [12,4,9,3,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,8,3⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,8,5⟩ : Frame) (by decide)
  change v 3+v 3-v 5-v 5 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,2,8,6⟩ : Frame) (by decide)
  change v 4+v 5-v 3-v 5 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,3,4,5,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-18:ℝ)*h0 + (18:ℝ)*h1 + (-9:ℝ)*h2 + (18:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-14:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (18:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (-9:ℝ)*h2 + (6:ℝ)*h3 + (6:ℝ)*h4

theorem pattern533 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8e5924ae4b2ca9471956c563688 f v) :
    Agrees v [13,9,7,4,1,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,2,8,0⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 2 = v 8+v 5-v 4-v 4 at h0
  have h1 := row real (⟨1,4,2,8,2⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,4,2,8,3⟩ : Frame) (by decide)
  change v 5+v 5-v 3-v 4 = v 8+v 5-v 4-v 4 at h2
  have h3 := row real (⟨1,4,2,8,6⟩ : Frame) (by decide)
  change v 1+v 5-v 2-v 3 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨1,6,3,4,3⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (-18:ℝ)*h2 + (9:ℝ)*h3 + (5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (-1:ℝ)*h2 + (-6:ℝ)*h3 + (1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (7:ℝ)*h1 + (-21:ℝ)*h2 + (4:ℝ)*h3 + (8:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (5:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (6:ℝ)*h4

theorem pattern534 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x924ae4b2b805903ac50a0a04688 f v) :
    Agrees v [7,12,9,4,1,3] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 0 = v 8+v 5-v 4-v 4 at h0
  have h1 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 0+v 3-v 5-v 0 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨2,8,6,7,3⟩ : Frame) (by decide)
  change v 5+v 5-v 4-v 3 = v 8+v 5-v 4-v 4 at h2
  have h3 := row real (⟨2,8,6,7,5⟩ : Frame) (by decide)
  change v 0+v 4-v 3-v 5 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨4,6,7,8,1⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 3 = v 8+v 5-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-6:ℝ)*h1 + (-8:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-6:ℝ)*h2 + (-2:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (2:ℝ)*h2 + (-4:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h3

end Erdos132.NineRationalSpectra25
#print axioms Erdos132.NineRationalSpectra25.pattern519
#print axioms Erdos132.NineRationalSpectra25.pattern523
#print axioms Erdos132.NineRationalSpectra25.pattern524
#print axioms Erdos132.NineRationalSpectra25.pattern526
#print axioms Erdos132.NineRationalSpectra25.pattern531
#print axioms Erdos132.NineRationalSpectra25.pattern532
#print axioms Erdos132.NineRationalSpectra25.pattern533
#print axioms Erdos132.NineRationalSpectra25.pattern534
