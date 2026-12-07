import NineRhombus

namespace Erdos132.NineRationalSpectra19
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern407 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x922964b4550142092c08b210688 f v) :
    Agrees v [7,9,4,13,1,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,6,8,0⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 1 = v 8+v 5-v 4-v 4 at h0
  have h1 := row real (⟨1,7,6,8,2⟩ : Frame) (by decide)
  change v 3+v 2-v 0-v 1 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,7,6,8,3⟩ : Frame) (by decide)
  change v 1+v 5-v 2-v 0 = v 8+v 5-v 4-v 4 at h2
  have h3 := row real (⟨1,7,6,8,4⟩ : Frame) (by decide)
  change v 2+v 4-v 5-v 4 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨1,7,6,8,5⟩ : Frame) (by decide)
  change v 0+v 4-v 5-v 2 = v 8+v 5-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h2 + (5:ℝ)*h3 + (-6:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (7:ℝ)*h1 + (-4:ℝ)*h2 + (-10:ℝ)*h3 + (12:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (5:ℝ)*h2 + (2:ℝ)*h3 + (-8:ℝ)*h4

theorem pattern409 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa2db6d82852cb4056202b890688 f v) :
    Agrees v [3,12,7,9,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,1,5,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨0,4,1,5,2⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 0 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨0,4,1,5,3⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 4 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨0,4,1,5,6⟩ : Frame) (by decide)
  change v 2+v 4-v 2-v 5 = v 8+v 3-v 0-v 0 at h3
  have h4 := row real (⟨1,4,3,8,3⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h1
  · change ((3:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h4

theorem pattern412 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db4daa9b55a6e8a85744a20688 f v) :
    Agrees v [7,13,3,1,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 0 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 4+v 2-v 5-v 0 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨2,8,6,7,3⟩ : Frame) (by decide)
  change v 5+v 3-v 2-v 3 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨2,8,6,7,4⟩ : Frame) (by decide)
  change v 0+v 3-v 5-v 2 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨2,8,6,7,6⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (7:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3 + (-11:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-3:ℝ)*h3 + (5:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h1 + (5:ℝ)*h2 + (-2:ℝ)*h3 + (-6:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-4:ℝ)*h3 + (2:ℝ)*h4

theorem pattern413 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6bb6d66ba4b225019a22060688 f v) :
    Agrees v [7,4,13,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨3,7,6,8,0⟩ : Frame) (by decide)
  change v 2+v 1-v 4-v 0 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨3,7,6,8,1⟩ : Frame) (by decide)
  change v 4+v 3-v 1-v 0 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨3,7,6,8,2⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 3 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨3,7,6,8,6⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨4,6,7,8,2⟩ : Frame) (by decide)
  change v 5+v 0-v 1-v 3 = v 8+v 3-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (2:ℝ)*h3 + (-4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (7:ℝ)*h1 + (1:ℝ)*h2 + (-11:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (5:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h1 + (5:ℝ)*h2 + (-6:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (4:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern414 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db6632597042c4201aa3060688 f v) :
    Agrees v [7,3,9,1,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,7,1⟩ : Frame) (by decide)
  change v 0+v 4-v 3-v 0 = v 8+v 2-v 1-v 1 at h0
  have h1 := row real (⟨0,3,2,7,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 2-v 1-v 1 at h1
  have h2 := row real (⟨0,3,2,7,4⟩ : Frame) (by decide)
  change v 3+v 0-v 4-v 3 = v 8+v 2-v 1-v 1 at h2
  have h3 := row real (⟨3,7,6,8,1⟩ : Frame) (by decide)
  change v 4+v 0-v 1-v 0 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨5,6,7,8,1⟩ : Frame) (by decide)
  change v 5+v 1-v 0-v 0 = v 8+v 1-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (5:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (8:ℝ)*h1 + (-9:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-8:ℝ)*h1 + (2:ℝ)*h2 + (-4:ℝ)*h3 + (7:ℝ)*h4

theorem pattern417 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db71c69476469db5415d560688 f v) :
    Agrees v [9,13,4,1,3,7] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 5 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨2,8,5,7,1⟩ : Frame) (by decide)
  change v 5+v 5-v 0-v 2 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨2,8,5,7,3⟩ : Frame) (by decide)
  change v 5+v 2-v 5-v 4 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨2,8,5,7,4⟩ : Frame) (by decide)
  change v 5+v 3-v 2-v 4 = v 8+v 4-v 3-v 3 at h3
  have h4 := row real (⟨2,8,5,7,5⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (4:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (-7:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (5:ℝ)*h2 + (-8:ℝ)*h3 + (2:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (5:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3 + (6:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((7:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h1 + (2:ℝ)*h2 + (-5:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern419 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49251456256a95475c09b760688 f v) :
    Agrees v [9,13,1,7,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨2,7,5,8,0⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 3 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨2,7,5,8,1⟩ : Frame) (by decide)
  change v 3+v 3-v 0-v 5 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨2,7,5,8,3⟩ : Frame) (by decide)
  change v 3+v 2-v 5-v 4 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨2,7,5,8,4⟩ : Frame) (by decide)
  change v 4+v 4-v 5-v 2 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨2,7,5,8,5⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (4:ℝ)*h1 + (1:ℝ)*h2 + (4:ℝ)*h3 + (-11:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (4:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h1 + (-5:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-6:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-8:ℝ)*h2 + (-5:ℝ)*h3 + (7:ℝ)*h4

theorem pattern422 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6dd71d92b74bacd86064a841688 f v) :
    Agrees v [9,7,13,1,4,3] := by
  have zero := diagonal real
  have h0 := row real (⟨2,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 1-v 0-v 4 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨2,7,6,8,1⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 1 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨2,7,6,8,3⟩ : Frame) (by decide)
  change v 4+v 3-v 3-v 5 = v 8+v 5-v 3-v 3 at h2
  have h3 := row real (⟨2,7,6,8,4⟩ : Frame) (by decide)
  change v 5+v 5-v 4-v 3 = v 8+v 5-v 3-v 3 at h3
  have h4 := row real (⟨2,7,6,8,5⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 5 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (1:ℝ)*h2 + (-1:ℝ)*h3 + (-5:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (9:ℝ)*h1 + (-11:ℝ)*h2 + (-7:ℝ)*h3 + (1:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (4:ℝ)*h2 + (5:ℝ)*h3 + (-2:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (7:ℝ)*h2 + (2:ℝ)*h3 + (-8:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h2 + (6:ℝ)*h3 + (-6:ℝ)*h4

end Erdos132.NineRationalSpectra19
#print axioms Erdos132.NineRationalSpectra19.pattern407
#print axioms Erdos132.NineRationalSpectra19.pattern409
#print axioms Erdos132.NineRationalSpectra19.pattern412
#print axioms Erdos132.NineRationalSpectra19.pattern413
#print axioms Erdos132.NineRationalSpectra19.pattern414
#print axioms Erdos132.NineRationalSpectra19.pattern417
#print axioms Erdos132.NineRationalSpectra19.pattern419
#print axioms Erdos132.NineRationalSpectra19.pattern422
