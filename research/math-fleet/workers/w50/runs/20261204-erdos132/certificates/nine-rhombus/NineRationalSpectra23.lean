import NineRhombus

namespace Erdos132.NineRationalSpectra23
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern490 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24928a34d48aacba89b5cae2688 f v) :
    Agrees v [13,1,3,7,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,3,5,1⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 5 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨0,6,3,5,2⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 1 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,6,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨0,6,3,5,8⟩ : Frame) (by decide)
  change v 5+v 1-v 1-v 1 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨1,8,6,7,0⟩ : Frame) (by decide)
  change v 0+v 5-v 4-v 3 = v 8+v 2-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-1:ℝ)*h1 + (12:ℝ)*h2 + (-10:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (10:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (6:ℝ)*h2 + (-5:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-9:ℝ)*h1 + (17:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-4:ℝ)*h1 + (9:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4

theorem pattern491 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9241221240806a46226e5122688 f v) :
    Agrees v [3,9,4,7,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,6,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 4 = v 8+v 0-v 4-v 4 at h0
  have h1 := row real (⟨0,8,6,7,2⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 3 = v 8+v 0-v 4-v 4 at h1
  have h2 := row real (⟨0,8,6,7,3⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 4 = v 8+v 0-v 4-v 4 at h2
  have h3 := row real (⟨0,8,6,7,4⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 2 = v 8+v 0-v 4-v 4 at h3
  have h4 := row real (⟨1,8,3,7,2⟩ : Frame) (by decide)
  change v 5+v 0-v 3-v 3 = v 8+v 0-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h2
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-2:ℝ)*h2 + (3:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2
  · change ((3:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (-6:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4

theorem pattern493 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db6aa0eb4ab4ec01511c162688 f v) :
    Agrees v [7,13,3,1,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,3,5,1⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 0 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨0,6,3,5,2⟩ : Frame) (by decide)
  change v 1+v 3-v 0-v 5 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,6,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨0,6,3,5,4⟩ : Frame) (by decide)
  change v 3+v 0-v 5-v 3 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨2,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 0 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (9:ℝ)*h1 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (5:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (-4:ℝ)*h3 + (1:ℝ)*h4

theorem pattern495 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d96996148989aa53529362688 f v) :
    Agrees v [12,4,7,9,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,8,3⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 4 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,8,4⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 5 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,2,8,5⟩ : Frame) (by decide)
  change v 2+v 2-v 3-v 5 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨4,6,5,8,0⟩ : Frame) (by decide)
  change v 3+v 4-v 2-v 1 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (9:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (9:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h1 + (3:ℝ)*h2 + (9:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h3 + (6:ℝ)*h4

theorem pattern500 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6db2cae3a2bb200e0a8b803688 f v) :
    Agrees v [7,13,9,4,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨3,8,4,6,0⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 0 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨3,8,4,6,1⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨3,8,4,6,2⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨3,8,4,6,4⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨3,8,4,6,5⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 4 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (7:ℝ)*h1 + (1:ℝ)*h2 + (-11:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (5:ℝ)*h2 + (-6:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (2:ℝ)*h3 + (-4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (5:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (4:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern502 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d85686d8b43762b5075a503688 f v) :
    Agrees v [4,13,7,1,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨2,5,3,6,0⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨2,5,3,6,1⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨2,5,3,6,3⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨2,5,3,6,8⟩ : Frame) (by decide)
  change v 3+v 0-v 3-v 3 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨2,6,7,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 2 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (4:ℝ)*h1 + (-9:ℝ)*h2 + (1:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-1:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern505 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49a4928da3138910a26cc88b688 f v) :
    Agrees v [9,7,1,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,5,2⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 2 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨0,1,4,5,3⟩ : Frame) (by decide)
  change v 2+v 1-v 2-v 4 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨0,1,4,5,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨0,4,3,7,2⟩ : Frame) (by decide)
  change v 1+v 1-v 0-v 4 = v 8+v 3-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (3:ℝ)*h1 + (-5:ℝ)*h2 + (3:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (7:ℝ)*h2 + (3:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2
  · change ((9:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-6:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h3

theorem pattern506 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49250c4cb94ba444ccaab8cb688 f v) :
    Agrees v [13,4,1,7,3,9] := by
  have zero := diagonal real
  have h0 := row real (⟨5,6,7,8,0⟩ : Frame) (by decide)
  change v 3+v 1-v 3-v 4 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨5,6,7,8,1⟩ : Frame) (by decide)
  change v 5+v 4-v 1-v 3 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨5,6,7,8,2⟩ : Frame) (by decide)
  change v 0+v 1-v 5-v 3 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨5,6,7,8,4⟩ : Frame) (by decide)
  change v 3+v 2-v 4-v 1 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨5,6,7,8,7⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-4:ℝ)*h1 + (-4:ℝ)*h2 + (-8:ℝ)*h3 + (10:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (-7:ℝ)*h2 + (-1:ℝ)*h3 + (11:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3 + (14:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (4:ℝ)*h1 + (-9:ℝ)*h2 + (-5:ℝ)*h3 + (3:ℝ)*h4

end Erdos132.NineRationalSpectra23
#print axioms Erdos132.NineRationalSpectra23.pattern490
#print axioms Erdos132.NineRationalSpectra23.pattern491
#print axioms Erdos132.NineRationalSpectra23.pattern493
#print axioms Erdos132.NineRationalSpectra23.pattern495
#print axioms Erdos132.NineRationalSpectra23.pattern500
#print axioms Erdos132.NineRationalSpectra23.pattern502
#print axioms Erdos132.NineRationalSpectra23.pattern505
#print axioms Erdos132.NineRationalSpectra23.pattern506
