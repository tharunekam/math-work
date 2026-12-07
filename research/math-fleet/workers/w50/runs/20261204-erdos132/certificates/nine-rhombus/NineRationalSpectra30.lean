import NineRhombus

namespace Erdos132.NineRationalSpectra30
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern598 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24164960965b02181172411c688 f v) :
    Agrees v [4,1,9,3,7] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,6,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 1 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,3,4,6,2⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 0 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,3,4,6,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨3,4,7,8,1⟩ : Frame) (by decide)
  change v 4+v 4-v 2-v 0 = v 8+v 3-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3

theorem pattern600 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x2492e96cb35275195a36455c688 f v) :
    Agrees v [13,1,7,3,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,4,6,1⟩ : Frame) (by decide)
  change v 0+v 1-v 5-v 2 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨0,5,4,6,2⟩ : Frame) (by decide)
  change v 1+v 2-v 1-v 5 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨0,5,4,6,3⟩ : Frame) (by decide)
  change v 2+v 5-v 2-v 1 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨0,5,4,6,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h3
  have h4 := row real (⟨3,7,6,8,0⟩ : Frame) (by decide)
  change v 2+v 5-v 3-v 2 = v 8+v 3-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-6:ℝ)*h2 + (8:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (-5:ℝ)*h2 + (11:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-9:ℝ)*h1 + (-15:ℝ)*h2 + (20:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-4:ℝ)*h1 + (2:ℝ)*h2 + (6:ℝ)*h3 + (3:ℝ)*h4

theorem pattern602 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d97042db90221b0e308d064688 f v) :
    Agrees v [7,4,9,1,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,5,6,1⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 3 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨0,3,5,6,4⟩ : Frame) (by decide)
  change v 3+v 0-v 3-v 1 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨0,3,5,6,5⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨1,7,6,8,0⟩ : Frame) (by decide)
  change v 0+v 1-v 4-v 0 = v 8+v 4-v 3-v 3 at h3
  have h4 := row real (⟨1,7,6,8,2⟩ : Frame) (by decide)
  change v 5+v 1-v 0-v 2 = v 8+v 4-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-4:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-9:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-6:ℝ)*h1 + (3:ℝ)*h2 + (-9:ℝ)*h3 + (7:ℝ)*h4

theorem pattern603 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb69b69a953652a1862742464688 f v) :
    Agrees v [13,3,4,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,2,7,1⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,4,2,7,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,4,2,7,3⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 5 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨0,4,2,7,6⟩ : Frame) (by decide)
  change v 4+v 5-v 2-v 5 = v 8+v 3-v 1-v 1 at h3
  have h4 := row real (⟨3,6,5,7,0⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 1 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (11:ℝ)*h1 + (-5:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (6:ℝ)*h1 + (2:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (20:ℝ)*h1 + (-15:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (8:ℝ)*h1 + (-6:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4

theorem pattern606 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db0db09a0c06d282449d0a4688 f v) :
    Agrees v [3,9,4,1,7,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,2,4,5,0⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 4 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨1,2,4,5,3⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 3 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨1,2,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨1,2,4,5,8⟩ : Frame) (by decide)
  change v 0+v 0-v 3-v 3 = v 8+v 5-v 2-v 2 at h3
  have h4 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 2 = v 8+v 0-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (3:ℝ)*h1 + (-3:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h2 + (-3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (3:ℝ)*h1 + (-2:ℝ)*h2 + (-3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h3 + (-6:ℝ)*h4

theorem pattern607 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4ab2aa6ab11aec854a992a4688 f v) :
    Agrees v [12,4,3,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,8,3⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,8,5⟩ : Frame) (by decide)
  change v 4+v 5-v 5-v 2 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,2,8,6⟩ : Frame) (by decide)
  change v 4+v 4-v 3-v 5 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,4,3,7,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h1 + (9:ℝ)*h2 + (-3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-18:ℝ)*h0 + (9:ℝ)*h1 + (27:ℝ)*h2 + (-9:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-14:ℝ)*h0 + (3:ℝ)*h1 + (21:ℝ)*h2 + (-3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (15:ℝ)*h2 + (-9:ℝ)*h3 + (6:ℝ)*h4

theorem pattern612 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6db2a914a4c46a10a34b564688 f v) :
    Agrees v [13,7,4,9,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,5,6,1⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 2 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨0,4,5,6,2⟩ : Frame) (by decide)
  change v 1+v 2-v 5-v 1 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨0,4,5,6,5⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨5,6,7,8,1⟩ : Frame) (by decide)
  change v 1+v 2-v 1-v 4 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨5,6,7,8,2⟩ : Frame) (by decide)
  change v 5+v 1-v 2-v 4 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (3:ℝ)*h1 + (4:ℝ)*h2 + (-4:ℝ)*h3 + (6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-24:ℝ)*h1 + (20:ℝ)*h2 + (6:ℝ)*h3 + (-9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-8:ℝ)*h1 + (11:ℝ)*h2 + (2:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (8:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern615 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49256a4eb42aad002b08402c688 f v) :
    Agrees v [7,13,1,4,12,3] := by
  have zero := diagonal real
  have h0 := row real (⟨2,7,5,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 0 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨2,7,5,8,1⟩ : Frame) (by decide)
  change v 4+v 5-v 0-v 0 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨2,7,5,8,3⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 5 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨2,7,5,8,4⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 5 = v 8+v 5-v 2-v 2 at h3
  have h4 := row real (⟨2,7,5,8,5⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (7:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h3 + (-11:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-4:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((12:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h1 + (2:ℝ)*h2 + (2:ℝ)*h3 + (-8:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (-3:ℝ)*h3 + (5:ℝ)*h4

end Erdos132.NineRationalSpectra30
#print axioms Erdos132.NineRationalSpectra30.pattern598
#print axioms Erdos132.NineRationalSpectra30.pattern600
#print axioms Erdos132.NineRationalSpectra30.pattern602
#print axioms Erdos132.NineRationalSpectra30.pattern603
#print axioms Erdos132.NineRationalSpectra30.pattern606
#print axioms Erdos132.NineRationalSpectra30.pattern607
#print axioms Erdos132.NineRationalSpectra30.pattern612
#print axioms Erdos132.NineRationalSpectra30.pattern615
