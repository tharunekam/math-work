import NineRhombus

namespace Erdos132.NineRationalSpectra15
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern318 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xaecb6c4eb2aa96911a95a71a288 f v) :
    Agrees v [13,9,7,4,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,7,5,6,0⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 3 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨2,7,5,6,1⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 2 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨2,7,5,6,3⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 1 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨2,7,5,6,5⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨2,7,5,6,8⟩ : Frame) (by decide)
  change v 2+v 5-v 4-v 3 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (8:ℝ)*h1 + (-9:ℝ)*h2 + (3:ℝ)*h3 + (-5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (-7:ℝ)*h2 + (11:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (5:ℝ)*h1 + (-4:ℝ)*h2 + (10:ℝ)*h3 + (-8:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (-3:ℝ)*h2 + (14:ℝ)*h3 + (-6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (-1:ℝ)*h2 + (9:ℝ)*h3 + (-2:ℝ)*h4

theorem pattern323 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d428545b227282a0122903288 f v) :
    Agrees v [3,13,4,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨0,5,1,6,2⟩ : Frame) (by decide)
  change v 1+v 5-v 2-v 4 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,6,3⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 5 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,6,8⟩ : Frame) (by decide)
  change v 4+v 5-v 2-v 5 = v 8+v 3-v 0-v 0 at h3
  have h4 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 4 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (3:ℝ)*h1 + (5:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h2 + (1:ℝ)*h4

theorem pattern329 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x828044820212a0262853288 f v) :
    Agrees v [1,7,3,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,3,6,1⟩ : Frame) (by decide)
  change v 0+v 1-v 4-v 0 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,5,3,6,2⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 0 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,5,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 1 = v 8+v 2-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h1 + (-4:ℝ)*h2 + (-2:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-4:ℝ)*h2 + (-3:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h3

theorem pattern332 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9248e31206e310901c28c11b288 f v) :
    Agrees v [4,7,9,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,1⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 4 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,3,5,6,4⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 0 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,3,5,6,5⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨3,5,4,8,1⟩ : Frame) (by decide)
  change v 1+v 1-v 2-v 0 = v 8+v 3-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3

theorem pattern334 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6daeb16ba1bb41101293223288 f v) :
    Agrees v [4,7,13,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 3+v 4-v 1-v 0 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨2,8,6,7,3⟩ : Frame) (by decide)
  change v 0+v 5-v 5-v 3 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨2,8,6,7,4⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 3 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨3,7,6,8,0⟩ : Frame) (by decide)
  change v 2+v 0-v 4-v 1 = v 8+v 3-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (-6:ℝ)*h1 + (-15:ℝ)*h2 + (18:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-2:ℝ)*h1 + (-7:ℝ)*h2 + (10:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3

theorem pattern337 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xc315d0431418c9b64a63288 f v) :
    Agrees v [1,7,13,3,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 5-v 3-v 1 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨2,8,5,7,1⟩ : Frame) (by decide)
  change v 4+v 3-v 5-v 1 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨2,8,5,7,4⟩ : Frame) (by decide)
  change v 1+v 0-v 5-v 3 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨2,8,5,7,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h3
  have h4 := row real (⟨3,8,4,6,0⟩ : Frame) (by decide)
  change v 2+v 5-v 1-v 4 = v 8+v 3-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h2 + (-4:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h2 + (-9:ℝ)*h3 + (1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-6:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h3

theorem pattern338 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9244205228a48a20222ca0a3288 f v) :
    Agrees v [4,7,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,3,7,1⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 4 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,5,3,7,2⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,5,3,7,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨2,4,5,8,0⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 0 = v 8+v 2-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3

theorem pattern341 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x104145904141360309363288 f v) :
    Agrees v [1,7,12,9,3,4] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 5 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨2,8,5,7,1⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 4 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨2,8,5,7,3⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 5 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨2,8,5,7,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h3
  have h4 := row real (⟨3,6,4,8,0⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 1 = v 8+v 4-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h2 + (-4:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (2:ℝ)*h2 + (-8:ℝ)*h3 + (1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h2 + (-5:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h3

end Erdos132.NineRationalSpectra15
#print axioms Erdos132.NineRationalSpectra15.pattern318
#print axioms Erdos132.NineRationalSpectra15.pattern323
#print axioms Erdos132.NineRationalSpectra15.pattern329
#print axioms Erdos132.NineRationalSpectra15.pattern332
#print axioms Erdos132.NineRationalSpectra15.pattern334
#print axioms Erdos132.NineRationalSpectra15.pattern337
#print axioms Erdos132.NineRationalSpectra15.pattern338
#print axioms Erdos132.NineRationalSpectra15.pattern341
