import NineRhombus

namespace Erdos132.NineRationalSpectra28
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern561 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xc011304c14085c6e326454c688 f v) :
    Agrees v [7,4,13,3,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,7,2,3,0⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 2 = v 8+v 4-v 4-v 4 at h0
  have h1 := row real (⟨1,7,2,3,2⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 3 = v 8+v 4-v 4-v 4 at h1
  have h2 := row real (⟨1,7,2,3,4⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 0 = v 8+v 4-v 4-v 4 at h2
  have h3 := row real (⟨1,7,2,3,5⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 5 = v 8+v 4-v 4-v 4 at h3
  have h4 := row real (⟨1,7,2,3,6⟩ : Frame) (by decide)
  change v 3+v 0-v 1-v 0 = v 8+v 4-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (4:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (5:ℝ)*h1 + (-1:ℝ)*h2 + (-7:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (2:ℝ)*h2 + (-7:ℝ)*h3 + (-5:ℝ)*h4

theorem pattern565 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d069141548b528420aa414688 f v) :
    Agrees v [3,4,7,13,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨0,5,1,7,2⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 5 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,7,3⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 1 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,7,4⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 1 = v 8+v 4-v 0-v 0 at h3
  have h4 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 0 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (5:ℝ)*h1 + (3:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h4

theorem pattern566 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6e46434c34c30d28c3510814688 f v) :
    Agrees v [3,9,7,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,7,3⟩ : Frame) (by decide)
  change v 2+v 4-v 2-v 3 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,2,1,7,4⟩ : Frame) (by decide)
  change v 3+v 2-v 4-v 3 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨1,2,6,8,3⟩ : Frame) (by decide)
  change v 2+v 4-v 2-v 0 = v 8+v 0-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h3

theorem pattern568 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db0d314355b41ca830ada14688 f v) :
    Agrees v [3,13,4,1,9,7] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨0,5,1,7,2⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 2 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,7,3⟩ : Frame) (by decide)
  change v 2+v 5-v 5-v 3 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,7,4⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 3 = v 8+v 4-v 0-v 0 at h3
  have h4 := row real (⟨2,6,5,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 5 = v 8+v 0-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (2:ℝ)*h1 + (4:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 5 = ((7:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4

theorem pattern571 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9241240a042089c4148dd0d4688 f v) :
    Agrees v [3,12,4,7,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,6,1⟩ : Frame) (by decide)
  change v 0+v 5-v 3-v 4 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,2,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,6,4⟩ : Frame) (by decide)
  change v 3+v 4-v 4-v 0 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,2,3,6,8⟩ : Frame) (by decide)
  change v 0+v 0-v 4-v 4 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨1,8,5,6,0⟩ : Frame) (by decide)
  change v 0+v 0-v 4-v 2 = v 8+v 0-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (3:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h1 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern574 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92451496551d89c122b52ad4688 f v) :
    Agrees v [9,12,3,7,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,6,2⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 2 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,1,3,6,4⟩ : Frame) (by decide)
  change v 3+v 5-v 3-v 4 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨0,1,3,6,7⟩ : Frame) (by decide)
  change v 3+v 4-v 5-v 4 = v 8+v 0-v 2-v 2 at h3
  have h4 := row real (⟨1,6,7,8,4⟩ : Frame) (by decide)
  change v 5+v 4-v 4-v 2 = v 8+v 2-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-6:ℝ)*h1
  · change ((9:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1
  · change ((9:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h1 + (6:ℝ)*h2 + (9:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h4

theorem pattern575 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24928aa4d48aa5bb4a4e3ad4688 f v) :
    Agrees v [12,1,3,7,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,3,6,1⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 2 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨0,5,3,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 1 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,5,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨0,5,3,6,8⟩ : Frame) (by decide)
  change v 5+v 1-v 1-v 1 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨3,5,4,8,2⟩ : Frame) (by decide)
  change v 5+v 3-v 3-v 2 = v 8+v 2-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (4:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (6:ℝ)*h2
  · change ((12:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (12:ℝ)*h1 + (-6:ℝ)*h2 + (8:ℝ)*h3 + (4:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h2
  · change ((12:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (8:ℝ)*h3 + (4:ℝ)*h4

theorem pattern577 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6da6da75d51d69c12a70ab14688 f v) :
    Agrees v [9,12,3,1,7,4] := by
  have zero := diagonal real
  have h0 := row real (⟨2,6,5,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 4 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨2,6,5,7,1⟩ : Frame) (by decide)
  change v 2+v 2-v 3-v 5 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨2,6,5,7,3⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 5 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨2,6,5,7,4⟩ : Frame) (by decide)
  change v 4+v 3-v 5-v 2 = v 8+v 2-v 3-v 3 at h3
  have h4 := row real (⟨2,6,5,7,5⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (6:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (-6:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (3:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (-7:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (-4:ℝ)*h2 + (-4:ℝ)*h3 + (7:ℝ)*h4

end Erdos132.NineRationalSpectra28
#print axioms Erdos132.NineRationalSpectra28.pattern561
#print axioms Erdos132.NineRationalSpectra28.pattern565
#print axioms Erdos132.NineRationalSpectra28.pattern566
#print axioms Erdos132.NineRationalSpectra28.pattern568
#print axioms Erdos132.NineRationalSpectra28.pattern571
#print axioms Erdos132.NineRationalSpectra28.pattern574
#print axioms Erdos132.NineRationalSpectra28.pattern575
#print axioms Erdos132.NineRationalSpectra28.pattern577
