import NineRhombus

namespace Erdos132.NineRationalSpectra08
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern184 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x90c8209428c888b209480401248 f v) :
    Agrees v [1,3,4,9,7,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,5,1⟩ : Frame) (by decide)
  change v 0+v 0-v 0-v 2 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,2,3,5,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,2,3,5,4⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 5 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,2,3,5,6⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨1,8,2,3,0⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 1 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h2 + (-4:ℝ)*h4

theorem pattern185 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6cb0db1435084cc30049b401248 f v) :
    Agrees v [1,3,4,7,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,6,7,2⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 2 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,6,7,4⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,6,7,6⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,6,7,8⟩ : Frame) (by decide)
  change v 2+v 4-v 3-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,3,5,4⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 5 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (-3:ℝ)*h2 + (1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern187 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x10600690242201a832d4691248 f v) :
    Agrees v [1,7,3,4,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,5,6,0⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨2,8,5,6,1⟩ : Frame) (by decide)
  change v 4+v 2-v 1-v 3 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨2,8,5,6,3⟩ : Frame) (by decide)
  change v 5+v 2-v 1-v 1 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨2,8,5,6,4⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 3 = v 8+v 2-v 0-v 0 at h3
  have h4 := row real (⟨2,8,5,6,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h3 + (-4:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-6:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (2:ℝ)*h3 + (-8:ℝ)*h4

theorem pattern189 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db69a61a0d20cb2117540d2248 f v) :
    Agrees v [4,7,3,1,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,3,7,0⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 3 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨1,4,3,7,2⟩ : Frame) (by decide)
  change v 4+v 3-v 1-v 0 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨1,4,3,7,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨1,4,3,7,6⟩ : Frame) (by decide)
  change v 1+v 3-v 0-v 3 = v 8+v 5-v 2-v 2 at h3
  have h4 := row real (⟨2,8,4,6,0⟩ : Frame) (by decide)
  change v 1+v 0-v 1-v 2 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h2 + (4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (4:ℝ)*h1 + (-6:ℝ)*h2 + (4:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h2 + (-3:ℝ)*h4

theorem pattern193 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xc381810b260acc31385a248 f v) :
    Agrees v [1,7,9,3,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 3-v 1 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 1 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨3,8,6,7,2⟩ : Frame) (by decide)
  change v 5+v 3-v 1-v 1 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨3,8,6,7,4⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 3 = v 8+v 3-v 0-v 0 at h3
  have h4 := row real (⟨3,8,6,7,6⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h3 + (-4:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h3 + (-6:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (2:ℝ)*h3 + (-8:ℝ)*h4

theorem pattern195 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d62d00255ba202c548b51a248 f v) :
    Agrees v [3,13,7,4,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,5,4,6,0⟩ : Frame) (by decide)
  change v 1+v 2-v 1-v 3 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨2,5,4,6,1⟩ : Frame) (by decide)
  change v 3+v 2-v 2-v 5 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨2,5,4,6,3⟩ : Frame) (by decide)
  change v 1+v 5-v 3-v 2 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨2,5,4,6,4⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h3
  have h4 := row real (⟨4,6,7,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 2 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (2:ℝ)*h2 + (-10:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-4:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4

theorem pattern196 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6e36dd71bb20450208053008448 f v) :
    Agrees v [1,4,7,3,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,5,8,2⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,5,8,3⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,5,8,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,5,8,6⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,3,6,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h2 + (1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-4:ℝ)*h2 + (2:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h2 + (3:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern200 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da2894252c15332808c518448 f v) :
    Agrees v [3,13,7,9,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,1,5,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨0,6,1,5,2⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 2 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨0,6,1,5,3⟩ : Frame) (by decide)
  change v 1+v 2-v 1-v 4 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨0,6,1,5,4⟩ : Frame) (by decide)
  change v 2+v 4-v 2-v 5 = v 8+v 3-v 0-v 0 at h3
  have h4 := row real (⟨4,7,5,8,0⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 2 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (3:ℝ)*h1 + (3:ℝ)*h2 + (5:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (3:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h3 + (1:ℝ)*h4

end Erdos132.NineRationalSpectra08
#print axioms Erdos132.NineRationalSpectra08.pattern184
#print axioms Erdos132.NineRationalSpectra08.pattern185
#print axioms Erdos132.NineRationalSpectra08.pattern187
#print axioms Erdos132.NineRationalSpectra08.pattern189
#print axioms Erdos132.NineRationalSpectra08.pattern193
#print axioms Erdos132.NineRationalSpectra08.pattern195
#print axioms Erdos132.NineRationalSpectra08.pattern196
#print axioms Erdos132.NineRationalSpectra08.pattern200
