import NineRhombus

namespace Erdos132.NineRationalSpectra06
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern145 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6ab6aadd54d68d96a6d2319408 f v) :
    Agrees v [13,7,3,4,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨1,6,2,3,0⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 0 = v 8+v 2-v 2-v 2 at h0
  have h1 := row real (⟨1,6,2,3,2⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 4 = v 8+v 2-v 2-v 2 at h1
  have h2 := row real (⟨1,6,2,3,7⟩ : Frame) (by decide)
  change v 5+v 5-v 3-v 5 = v 8+v 2-v 2-v 2 at h2
  have h3 := row real (⟨1,6,7,8,0⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 1 = v 8+v 2-v 5-v 5 at h3
  have h4 := row real (⟨1,6,7,8,4⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 5 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (7:ℝ)*h1 + (-4:ℝ)*h2 + (-7:ℝ)*h3 + (9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (2:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (4:ℝ)*h1 + (-6:ℝ)*h2 + (-4:ℝ)*h3 + (7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-4:ℝ)*h1 + (6:ℝ)*h2 + (-9:ℝ)*h3 + (6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h3 + (5:ℝ)*h4

theorem pattern146 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6db2c36992cb4b70d6cc719408 f v) :
    Agrees v [13,4,9,7,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 4 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 4+v 4-v 5-v 1 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨2,8,6,7,3⟩ : Frame) (by decide)
  change v 3+v 5-v 4-v 1 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨3,5,4,8,0⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 3 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨4,7,5,8,0⟩ : Frame) (by decide)
  change v 2+v 4-v 1-v 3 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (15:ℝ)*h0 + (10:ℝ)*h1 + (-8:ℝ)*h2 + (-4:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (11:ℝ)*h0 + (3:ℝ)*h1 + (-5:ℝ)*h2 + (-9:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (10:ℝ)*h0 + (11:ℝ)*h1 + (-1:ℝ)*h2 + (-7:ℝ)*h3 + (-7:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (8:ℝ)*h0 + (14:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (9:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern147 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6da61195845c45c0500c240a408 f v) :
    Agrees v [1,4,3,7,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 2 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,3,1,7,2⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 2 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,3,1,7,5⟩ : Frame) (by decide)
  change v 2+v 1-v 0-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,8,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 5 = v 8+v 2-v 2-v 2 at h3
  have h4 := row real (⟨0,8,4,5,6⟩ : Frame) (by decide)
  change v 1+v 3-v 4-v 0 = v 8+v 2-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h1
  · change ((1:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h3

theorem pattern148 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24928c48a30a02188c20381a408 f v) :
    Agrees v [7,1,3,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,4,5,1⟩ : Frame) (by decide)
  change v 0+v 4-v 0-v 1 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,6,4,5,2⟩ : Frame) (by decide)
  change v 1+v 0-v 1-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,6,4,5,4⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨1,8,5,7,0⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 0 = v 8+v 2-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-9:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-4:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3

theorem pattern149 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x48a69a0526495426c25442c3408 f v) :
    Agrees v [7,4,1,3,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,5,6,0⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 0 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨1,8,5,6,2⟩ : Frame) (by decide)
  change v 4+v 1-v 0-v 5 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨1,8,5,6,3⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 3 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨1,8,5,6,4⟩ : Frame) (by decide)
  change v 5+v 3-v 1-v 0 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨1,8,5,6,5⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-4:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2 + (4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2 + (5:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (7:ℝ)*h1 + (1:ℝ)*h2 + (7:ℝ)*h3 + (-11:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-2:ℝ)*h2 + (7:ℝ)*h3 + (-6:ℝ)*h4

theorem pattern150 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db71c6636497206cc8c2303408 f v) :
    Agrees v [7,4,9,1,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,2,5,6,0⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 0 = v 8+v 2-v 4-v 4 at h0
  have h1 := row real (⟨1,2,5,6,3⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 3 = v 8+v 2-v 4-v 4 at h1
  have h2 := row real (⟨1,2,5,6,5⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 2-v 4-v 4 at h2
  have h3 := row real (⟨1,6,4,8,0⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 1 = v 8+v 4-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-6:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h3

theorem pattern152 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49251390d60b32c4e226384b408 f v) :
    Agrees v [13,7,1,4,3,9] := by
  have zero := diagonal real
  have h0 := row real (⟨2,5,4,6,0⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 1 = v 8+v 5-v 4-v 4 at h0
  have h1 := row real (⟨2,5,4,6,3⟩ : Frame) (by decide)
  change v 2+v 0-v 1-v 3 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨2,5,4,6,4⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h2
  have h3 := row real (⟨2,5,4,6,7⟩ : Frame) (by decide)
  change v 1+v 2-v 3-v 2 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨5,6,7,8,0⟩ : Frame) (by decide)
  change v 3+v 1-v 1-v 4 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-7:ℝ)*h1 + (4:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-1:ℝ)*h1 + (8:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-4:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-3:ℝ)*h1 + (11:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-15:ℝ)*h0 + (-9:ℝ)*h1 + (20:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern154 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x921a6930924b4030130800d3408 f v) :
    Agrees v [1,3,7,4,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,8,2⟩ : Frame) (by decide)
  change v 1+v 0-v 0-v 3 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,3,8,3⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 1 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,8,4⟩ : Frame) (by decide)
  change v 2+v 2-v 1-v 5 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,3,8,6⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,1,3,6⟩ : Frame) (by decide)
  change v 2+v 0-v 3-v 1 = v 8+v 1-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-5:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h4

end Erdos132.NineRationalSpectra06
#print axioms Erdos132.NineRationalSpectra06.pattern145
#print axioms Erdos132.NineRationalSpectra06.pattern146
#print axioms Erdos132.NineRationalSpectra06.pattern147
#print axioms Erdos132.NineRationalSpectra06.pattern148
#print axioms Erdos132.NineRationalSpectra06.pattern149
#print axioms Erdos132.NineRationalSpectra06.pattern150
#print axioms Erdos132.NineRationalSpectra06.pattern152
#print axioms Erdos132.NineRationalSpectra06.pattern154
