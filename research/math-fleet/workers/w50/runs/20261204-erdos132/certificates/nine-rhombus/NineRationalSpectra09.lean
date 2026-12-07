import NineRhombus

namespace Erdos132.NineRationalSpectra09
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern201 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb5c25460365b09a2d064b441448 f v) :
    Agrees v [4,1,7,3,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,1⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 3 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,3,2,5,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,3,2,5,6⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 1 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,3,2,5,8⟩ : Frame) (by decide)
  change v 2+v 0-v 3-v 4 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,5,3,7,8⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 5 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h1
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h1 + (-4:ℝ)*h2
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h1
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h1 + (-4:ℝ)*h2 + (-4:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (6:ℝ)*h1 + (-8:ℝ)*h2 + (-4:ℝ)*h3 + (-4:ℝ)*h4

theorem pattern202 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x81b0da2d366b088819503081448 f v) :
    Agrees v [1,3,4,7,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,2,3,1⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 0 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,5,2,3,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,5,2,3,4⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 5 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,5,2,3,6⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 3 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,8,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 1 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h3 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (-4:ℝ)*h4

theorem pattern203 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xc38046c31042e02628c1448 f v) :
    Agrees v [1,7,9,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 3 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨2,8,5,7,1⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 4 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨2,8,5,7,3⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 4 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨2,8,5,7,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (-4:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-6:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h3

theorem pattern204 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92500510000328b25a64a689448 f v) :
    Agrees v [3,1,4,7,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,5,1⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 3 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,5,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,2,3,5,4⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 4 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,2,3,5,6⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,2,3,5,8⟩ : Frame) (by decide)
  change v 3+v 3-v 0-v 5 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (3:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-3:ℝ)*h1 + (6:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern207 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db4db5146cb51330a7598d1448 f v) :
    Agrees v [12,7,3,1,4,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,6,3,5,0⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 1 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨1,6,3,5,2⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 2 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨1,6,3,5,3⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨1,6,3,5,4⟩ : Frame) (by decide)
  change v 5+v 2-v 1-v 4 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨1,6,3,5,7⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 2 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-2:ℝ)*h1 + (8:ℝ)*h2 + (-2:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (12:ℝ)*h2 + (-6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (8:ℝ)*h2 + (-2:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (4:ℝ)*h1 + (8:ℝ)*h2 + (-8:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (12:ℝ)*h3 + (-6:ℝ)*h4

theorem pattern209 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49a41201049b54020a2dc0d9448 f v) :
    Agrees v [3,7,1,4,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨2,6,4,5,0⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 1 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨2,6,4,5,1⟩ : Frame) (by decide)
  change v 4+v 2-v 3-v 1 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨2,6,4,5,3⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 2 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨2,6,4,5,4⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h3
  have h4 := row real (⟨3,7,5,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 0 = v 8+v 0-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (3:ℝ)*h2 + (-5:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (-11:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h3

theorem pattern210 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6eb69a6db4aab4975c451b19448 f v) :
    Agrees v [16,7,3,1,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨1,6,3,5,0⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 1 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨1,6,3,5,2⟩ : Frame) (by decide)
  change v 1+v 5-v 3-v 1 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨1,6,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨1,6,3,5,4⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 3 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨3,5,7,8,0⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 5 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((16:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (9:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (13:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (15:ℝ)*h2 + (-12:ℝ)*h3 + (5:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-15:ℝ)*h1 + (23:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h4
  · change ((16:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (4:ℝ)*h1 + (12:ℝ)*h2 + (-16:ℝ)*h3 + (4:ℝ)*h4

theorem pattern215 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d0ad4aab42a0d219a5405a448 f v) :
    Agrees v [4,7,3,9,13,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,4,5,1⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 5 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,6,4,5,3⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 5 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,6,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨2,8,4,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 1 = v 8+v 2-v 5-v 5 at h3
  have h4 := row real (⟨2,8,4,7,1⟩ : Frame) (by decide)
  change v 4+v 0-v 1-v 3 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (4:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h2 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (4:ℝ)*h1 + (-2:ℝ)*h2 + (-7:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (1:ℝ)*h3

end Erdos132.NineRationalSpectra09
#print axioms Erdos132.NineRationalSpectra09.pattern201
#print axioms Erdos132.NineRationalSpectra09.pattern202
#print axioms Erdos132.NineRationalSpectra09.pattern203
#print axioms Erdos132.NineRationalSpectra09.pattern204
#print axioms Erdos132.NineRationalSpectra09.pattern207
#print axioms Erdos132.NineRationalSpectra09.pattern209
#print axioms Erdos132.NineRationalSpectra09.pattern210
#print axioms Erdos132.NineRationalSpectra09.pattern215
