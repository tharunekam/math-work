import NineRhombus

namespace Erdos132.NineRationalSpectra29
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern579 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db75d69d4ed6d28ac66cb14688 f v) :
    Agrees v [13,9,4,1,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,3,7,0⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 4 = v 8+v 1-v 5-v 5 at h0
  have h1 := row real (⟨1,4,3,7,2⟩ : Frame) (by decide)
  change v 4+v 2-v 4-v 3 = v 8+v 1-v 5-v 5 at h1
  have h2 := row real (⟨1,4,3,7,3⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 1-v 5-v 5 at h2
  have h3 := row real (⟨1,4,3,7,6⟩ : Frame) (by decide)
  change v 4+v 3-v 2-v 3 = v 8+v 1-v 5-v 5 at h3
  have h4 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 4+v 2-v 4-v 5 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-15:ℝ)*h1 + (20:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (11:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern581 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92292456c51452d31530a354688 f v) :
    Agrees v [13,7,3,9,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,3,6,1⟩ : Frame) (by decide)
  change v 0+v 4-v 1-v 5 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,4,3,6,2⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,4,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,4,3,6,8⟩ : Frame) (by decide)
  change v 1+v 4-v 5-v 4 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨1,7,4,8,0⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 1 = v 8+v 2-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-5:ℝ)*h1 + (6:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-4:ℝ)*h1 + (10:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-12:ℝ)*h1 + (17:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-10:ℝ)*h1 + (12:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (9:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4

theorem pattern582 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d56956d45151caa434c354688 f v) :
    Agrees v [13,4,3,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,3,6,1⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,4,3,6,2⟩ : Frame) (by decide)
  change v 1+v 4-v 5-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,4,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,4,3,6,5⟩ : Frame) (by decide)
  change v 4+v 5-v 1-v 5 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨3,6,7,8,1⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 2 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (11:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-15:ℝ)*h1 + (20:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4

theorem pattern584 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db76b6ab4eba9c4eb4a5954688 f v) :
    Agrees v [9,12,4,1,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,6,1⟩ : Frame) (by decide)
  change v 0+v 5-v 4-v 3 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,2,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,6,4⟩ : Frame) (by decide)
  change v 3+v 4-v 5-v 3 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,2,3,6,7⟩ : Frame) (by decide)
  change v 5+v 5-v 3-v 3 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨1,7,6,8,0⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (12:ℝ)*h1 + (-12:ℝ)*h2 + (-3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (7:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (4:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h3 + (4:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h2 + (5:ℝ)*h3 + (1:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4

theorem pattern586 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6dae96dd3417400c036221c688 f v) :
    Agrees v [7,4,13,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,4,6,1⟩ : Frame) (by decide)
  change v 0+v 1-v 5-v 0 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨0,5,4,6,3⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 1 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,5,4,6,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨0,5,4,6,7⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 5 = v 8+v 4-v 3-v 3 at h3
  have h4 := row real (⟨3,8,5,7,0⟩ : Frame) (by decide)
  change v 2+v 1-v 4-v 0 = v 8+v 3-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (-4:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (9:ℝ)*h1 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (5:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4

theorem pattern587 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49229028a0da20a01171305c688 f v) :
    Agrees v [4,3,1,7,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,2,7,1⟩ : Frame) (by decide)
  change v 0+v 3-v 3-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,5,2,7,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,5,2,7,3⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 2 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨2,5,4,8,1⟩ : Frame) (by decide)
  change v 3+v 3-v 4-v 0 = v 8+v 1-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (6:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-1:ℝ)*h1 + (6:ℝ)*h2 + (-3:ℝ)*h3

theorem pattern590 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92462072402091261c69009c688 f v) :
    Agrees v [3,9,7,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,8,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,8,3⟩ : Frame) (by decide)
  change v 2+v 3-v 2-v 4 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,2,1,8,5⟩ : Frame) (by decide)
  change v 4+v 2-v 3-v 4 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨2,8,6,7,3⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 4 = v 8+v 0-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h3

theorem pattern597 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4934907184c24c380caa411c688 f v) :
    Agrees v [4,9,1,3,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,4,6,1⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 4 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨0,2,4,6,3⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 2 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨0,2,4,6,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨2,6,7,8,1⟩ : Frame) (by decide)
  change v 4+v 4-v 1-v 0 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨5,8,6,7,1⟩ : Frame) (by decide)
  change v 5+v 0-v 4-v 1 = v 8+v 3-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (18:ℝ)*h1 + (-9:ℝ)*h2 + (-7:ℝ)*h3 + (4:ℝ)*h4

end Erdos132.NineRationalSpectra29
#print axioms Erdos132.NineRationalSpectra29.pattern579
#print axioms Erdos132.NineRationalSpectra29.pattern581
#print axioms Erdos132.NineRationalSpectra29.pattern582
#print axioms Erdos132.NineRationalSpectra29.pattern584
#print axioms Erdos132.NineRationalSpectra29.pattern586
#print axioms Erdos132.NineRationalSpectra29.pattern587
#print axioms Erdos132.NineRationalSpectra29.pattern590
#print axioms Erdos132.NineRationalSpectra29.pattern597
