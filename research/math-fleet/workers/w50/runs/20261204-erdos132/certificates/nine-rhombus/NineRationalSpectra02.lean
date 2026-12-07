import NineRhombus

namespace Erdos132.NineRationalSpectra02
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern063 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db69a71a8d27188840e5898440 f v) :
    Agrees v [7,9,3,1,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,7,1⟩ : Frame) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,4,7,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,4,7,5⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 3 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨1,2,3,6,0⟩ : Frame) (by decide)
  change v 0+v 0-v 1-v 3 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨1,2,3,6,8⟩ : Frame) (by decide)
  change v 2+v 2-v 3-v 3 = v 8+v 5-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (8:ℝ)*h1 + (-5:ℝ)*h2 + (2:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h1 + (-6:ℝ)*h2 + (1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (10:ℝ)*h0 + (-2:ℝ)*h1 + (-4:ℝ)*h2 + (-4:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern064 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb45b6aa15218a51a0a363089440 f v) :
    Agrees v [3,7,4,9,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,1,2,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,8,1,2,3⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 5 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,8,1,2,4⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,1,2,5⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 2 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨4,5,6,8,0⟩ : Frame) (by decide)
  change v 2+v 1-v 1-v 0 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h2 + (-5:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h3 + (1:ℝ)*h4

theorem pattern071 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6db2c365a5c35b85a940719440 f v) :
    Agrees v [13,4,9,7,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 4 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 3 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨3,8,6,7,2⟩ : Frame) (by decide)
  change v 4+v 4-v 5-v 1 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨3,8,6,7,4⟩ : Frame) (by decide)
  change v 3+v 5-v 1-v 4 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨4,7,5,8,0⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 3 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (-4:ℝ)*h1 + (10:ℝ)*h2 + (-8:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (11:ℝ)*h0 + (-9:ℝ)*h1 + (3:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (10:ℝ)*h0 + (-7:ℝ)*h1 + (11:ℝ)*h2 + (-1:ℝ)*h3 + (-7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (-3:ℝ)*h1 + (14:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (-1:ℝ)*h1 + (9:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern074 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb55aebaada92a2868515c602440 f v) :
    Agrees v [7,9,3,4,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,5,1⟩ : Frame) (by decide)
  change v 0+v 3-v 5-v 0 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,4,5,6⟩ : Frame) (by decide)
  change v 0+v 5-v 5-v 3 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨1,8,4,6,0⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 2-v 5-v 5 at h3
  have h4 := row real (⟨1,8,4,6,2⟩ : Frame) (by decide)
  change v 4+v 2-v 0-v 0 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (8:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (5:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((12:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-8:ℝ)*h1 + (2:ℝ)*h2 + (-4:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h3

theorem pattern075 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb68b68aad09342b8987646c2440 f v) :
    Agrees v [3,12,4,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,5,1⟩ : Frame) (by decide)
  change v 0+v 4-v 5-v 3 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,3,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,3,4,5,6⟩ : Frame) (by decide)
  change v 0+v 0-v 5-v 5 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,3,4,5,7⟩ : Frame) (by decide)
  change v 3+v 5-v 0-v 5 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨0,6,1,2,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (-6:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4

theorem pattern077 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9248d989c32c2d9453b034ca440 f v) :
    Agrees v [13,4,7,3,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,5,2,6,0⟩ : Frame) (by decide)
  change v 0+v 2-v 0-v 1 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨1,5,2,6,2⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨1,5,2,6,3⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 1 = v 8+v 5-v 3-v 3 at h2
  have h3 := row real (⟨1,5,2,6,8⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 4 = v 8+v 5-v 3-v 3 at h3
  have h4 := row real (⟨3,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 3 = v 8+v 3-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (-4:ℝ)*h2 + (2:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (4:ℝ)*h1 + (-7:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (11:ℝ)*h1 + (-3:ℝ)*h2 + (-5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (8:ℝ)*h1 + (-1:ℝ)*h2 + (-6:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (20:ℝ)*h1 + (-9:ℝ)*h2 + (-15:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern078 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92430c69c2a14e510b2d34ca440 f v) :
    Agrees v [13,3,7,4,1,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,6,2,4,0⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 2 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨1,6,2,4,2⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 5 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨1,6,2,4,3⟩ : Frame) (by decide)
  change v 2+v 1-v 0-v 4 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨1,6,2,4,8⟩ : Frame) (by decide)
  change v 4+v 4-v 1-v 1 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨5,7,6,8,1⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 4 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h2 + (-1:ℝ)*h3 + (5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (7:ℝ)*h2 + (2:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h2 + (3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (4:ℝ)*h3 + (6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (12:ℝ)*h0 + (-13:ℝ)*h1 + (12:ℝ)*h2 + (9:ℝ)*h3 + (-6:ℝ)*h4

theorem pattern081 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8648a4491b2d50db54a4285a440 f v) :
    Agrees v [13,4,3,9,1,7] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,4,5,1⟩ : Frame) (by decide)
  change v 0+v 4-v 1-v 5 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,6,4,5,3⟩ : Frame) (by decide)
  change v 1+v 5-v 5-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,6,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨4,5,7,8,1⟩ : Frame) (by decide)
  change v 1+v 5-v 2-v 5 = v 8+v 2-v 4-v 4 at h3
  have h4 := row real (⟨4,5,7,8,3⟩ : Frame) (by decide)
  change v 5+v 4-v 1-v 2 = v 8+v 2-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-8:ℝ)*h1 + (11:ℝ)*h2 + (2:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-24:ℝ)*h1 + (20:ℝ)*h2 + (6:ℝ)*h3 + (-9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (8:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (3:ℝ)*h1 + (4:ℝ)*h2 + (-4:ℝ)*h3 + (6:ℝ)*h4

end Erdos132.NineRationalSpectra02
#print axioms Erdos132.NineRationalSpectra02.pattern063
#print axioms Erdos132.NineRationalSpectra02.pattern064
#print axioms Erdos132.NineRationalSpectra02.pattern071
#print axioms Erdos132.NineRationalSpectra02.pattern074
#print axioms Erdos132.NineRationalSpectra02.pattern075
#print axioms Erdos132.NineRationalSpectra02.pattern077
#print axioms Erdos132.NineRationalSpectra02.pattern078
#print axioms Erdos132.NineRationalSpectra02.pattern081
