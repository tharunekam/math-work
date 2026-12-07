import NineRhombus

namespace Erdos132.NineRationalSpectra22
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern476 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9247246599116ac0d189831a688 f v) :
    Agrees v [13,4,7,3,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨3,8,5,6,0⟩ : Frame) (by decide)
  change v 2+v 1-v 2-v 3 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨3,8,5,6,1⟩ : Frame) (by decide)
  change v 3+v 3-v 4-v 1 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨3,8,5,6,2⟩ : Frame) (by decide)
  change v 0+v 1-v 5-v 2 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨3,8,5,6,4⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 3 = v 8+v 3-v 4-v 4 at h3
  have h4 := row real (⟨5,7,6,8,2⟩ : Frame) (by decide)
  change v 5+v 3-v 2-v 1 = v 8+v 3-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (10:ℝ)*h1 + (-4:ℝ)*h2 + (-8:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (10:ℝ)*h0 + (11:ℝ)*h1 + (-7:ℝ)*h2 + (-1:ℝ)*h3 + (-7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (14:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (9:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (11:ℝ)*h0 + (3:ℝ)*h1 + (-9:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4

theorem pattern477 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9247246632e171aa5395131a688 f v) :
    Agrees v [12,4,7,3,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 4 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,8,4⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 4 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,2,8,5⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 4 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨2,3,5,7,4⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 4 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (-3:ℝ)*h1 + (3:ℝ)*h2 + (15:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-9:ℝ)*h1 + (-3:ℝ)*h2 + (9:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (-9:ℝ)*h1 + (9:ℝ)*h2 + (21:ℝ)*h3 + (6:ℝ)*h4

theorem pattern478 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb5da6b759a91562ae929a31a688 f v) :
    Agrees v [13,4,7,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,4,6,1⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 1 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨0,7,4,6,2⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 5 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,7,4,6,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨0,7,4,6,5⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 1 = v 8+v 4-v 3-v 3 at h3
  have h4 := row real (⟨4,7,5,8,1⟩ : Frame) (by decide)
  change v 2+v 5-v 1-v 3 = v 8+v 3-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (5:ℝ)*h1 + (6:ℝ)*h2 + (-7:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (4:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (11:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-18:ℝ)*h1 + (20:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (8:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4

theorem pattern480 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x914915924a9cb154cab03b1a688 f v) :
    Agrees v [13,9,3,7,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,5,1⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 5 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,2,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,5,4⟩ : Frame) (by decide)
  change v 3+v 5-v 3-v 4 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨2,5,6,8,1⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 3 = v 8+v 2-v 4-v 4 at h3
  have h4 := row real (⟨3,5,7,8,1⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 3 = v 8+v 2-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (11:ℝ)*h1 + (-6:ℝ)*h2 + (6:ℝ)*h3 + (-9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (8:ℝ)*h1 + (-2:ℝ)*h2 + (2:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (9:ℝ)*h3 + (-7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (7:ℝ)*h1 + (-5:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (6:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4

theorem pattern482 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x26920da442a520494190d822688 f v) :
    Agrees v [4,1,9,13,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨4,7,5,8,0⟩ : Frame) (by decide)
  change v 3+v 0-v 2-v 4 = v 8+v 5-v 1-v 1 at h0
  have h1 := row real (⟨4,7,5,8,1⟩ : Frame) (by decide)
  change v 4+v 0-v 4-v 5 = v 8+v 5-v 1-v 1 at h1
  have h2 := row real (⟨4,7,5,8,2⟩ : Frame) (by decide)
  change v 4+v 1-v 0-v 5 = v 8+v 5-v 1-v 1 at h2
  have h3 := row real (⟨4,7,5,8,3⟩ : Frame) (by decide)
  change v 4+v 4-v 2-v 0 = v 8+v 5-v 1-v 1 at h3
  have h4 := row real (⟨4,7,5,8,5⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 5-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h1 + (8:ℝ)*h2 + (-4:ℝ)*h3 + (-2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-9:ℝ)*h1 + (12:ℝ)*h2 + (-4:ℝ)*h3 + (-6:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (4:ℝ)*h2 + (-2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (2:ℝ)*h4

theorem pattern486 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49289296548a96231529da62688 f v) :
    Agrees v [13,7,1,9,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,3,5,1⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 1 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨0,6,3,5,2⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 4 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,6,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨0,6,3,5,4⟩ : Frame) (by decide)
  change v 3+v 4-v 1-v 5 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨0,6,3,5,7⟩ : Frame) (by decide)
  change v 1+v 2-v 5-v 4 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (11:ℝ)*h2 + (-7:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (9:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (8:ℝ)*h1 + (3:ℝ)*h2 + (4:ℝ)*h3 + (-5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (14:ℝ)*h2 + (-3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (5:ℝ)*h1 + (10:ℝ)*h2 + (-4:ℝ)*h3 + (-8:ℝ)*h4

theorem pattern487 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6daaaa284aab40613b1b0e2688 f v) :
    Agrees v [4,13,3,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,3,5,1⟩ : Frame) (by decide)
  change v 0+v 3-v 3-v 5 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨0,6,3,5,2⟩ : Frame) (by decide)
  change v 1+v 5-v 3-v 0 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,6,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨0,6,3,5,4⟩ : Frame) (by decide)
  change v 3+v 5-v 5-v 0 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 3 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (7:ℝ)*h1 + (-9:ℝ)*h2 + (4:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4

theorem pattern488 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da9516849a15c02366b0e2688 f v) :
    Agrees v [4,13,3,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,3,5,1⟩ : Frame) (by decide)
  change v 0+v 3-v 5-v 3 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨0,6,3,5,2⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 3 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,6,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨0,6,3,5,7⟩ : Frame) (by decide)
  change v 3+v 5-v 0-v 5 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨4,8,5,7,0⟩ : Frame) (by decide)
  change v 3+v 0-v 2-v 3 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (4:ℝ)*h1 + (-6:ℝ)*h2 + (4:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h2 + (4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h2 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (1:ℝ)*h4

end Erdos132.NineRationalSpectra22
#print axioms Erdos132.NineRationalSpectra22.pattern476
#print axioms Erdos132.NineRationalSpectra22.pattern477
#print axioms Erdos132.NineRationalSpectra22.pattern478
#print axioms Erdos132.NineRationalSpectra22.pattern480
#print axioms Erdos132.NineRationalSpectra22.pattern482
#print axioms Erdos132.NineRationalSpectra22.pattern486
#print axioms Erdos132.NineRationalSpectra22.pattern487
#print axioms Erdos132.NineRationalSpectra22.pattern488
