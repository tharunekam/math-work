import NineRhombus

namespace Erdos132.NineRationalSpectra05
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern131 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d94db20b65205d02a70368a208 f v) :
    Agrees v [7,3,4,1,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,2,4,1⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 4 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,6,2,4,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,6,2,4,3⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 2 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,6,2,4,5⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 2 = v 8+v 1-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h2 + (5:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h2 + (4:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (9:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern132 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6cb68a61075961d8d32882d2208 f v) :
    Agrees v [7,3,4,1,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,2,4,1⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 2 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,8,2,4,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,8,2,4,3⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 3 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,8,2,4,5⟩ : Frame) (by decide)
  change v 2+v 3-v 3-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨2,8,5,7,1⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 2 = v 8+v 1-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (5:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h2 + (4:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-7:ℝ)*h1 + (6:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern134 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb65a6db29b24aa945572051a208 f v) :
    Agrees v [13,4,7,9,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨1,5,3,4,0⟩ : Frame) (by decide)
  change v 0+v 2-v 0-v 1 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨1,5,3,4,2⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 1 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨1,5,3,4,3⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨1,5,3,4,6⟩ : Frame) (by decide)
  change v 5+v 1-v 5-v 5 = v 8+v 3-v 4-v 4 at h3
  have h4 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 4 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-4:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-7:ℝ)*h1 + (4:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-9:ℝ)*h1 + (20:ℝ)*h2 + (-15:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (11:ℝ)*h2 + (-5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (8:ℝ)*h2 + (-6:ℝ)*h3 + (4:ℝ)*h4

theorem pattern135 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4d44928d425260c4626c571a208 f v) :
    Agrees v [9,7,1,4,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨2,4,3,8,0⟩ : Frame) (by decide)
  change v 1+v 1-v 0-v 3 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨2,4,3,8,1⟩ : Frame) (by decide)
  change v 5+v 3-v 0-v 1 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨2,4,3,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨2,4,3,8,5⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 4 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨2,4,3,8,6⟩ : Frame) (by decide)
  change v 0+v 4-v 1-v 3 = v 8+v 4-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (4:ℝ)*h2 + (-3:ℝ)*h3 + (-5:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (7:ℝ)*h2 + (-3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (10:ℝ)*h2 + (-3:ℝ)*h3 + (-8:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (12:ℝ)*h2 + (-9:ℝ)*h3 + (-6:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (9:ℝ)*h1 + (-8:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h4

theorem pattern137 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6cb69a6592d9690098303298408 f v) :
    Agrees v [7,3,4,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨3,6,4,8,0⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 1 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨3,6,4,8,1⟩ : Frame) (by decide)
  change v 0+v 0-v 4-v 2 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨3,6,4,8,2⟩ : Frame) (by decide)
  change v 0+v 2-v 0-v 1 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨3,6,4,8,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 1-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h2 + (5:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (3:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2 + (4:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-7:ℝ)*h1 + (-2:ℝ)*h2 + (1:ℝ)*h3

theorem pattern138 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db65a2594d96d00a80cc298408 f v) :
    Agrees v [7,3,4,1,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 2 = v 8+v 1-v 3-v 3 at h0
  have h1 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 4+v 2-v 0-v 5 = v 8+v 1-v 3-v 3 at h1
  have h2 := row real (⟨2,8,6,7,3⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 1 = v 8+v 1-v 3-v 3 at h2
  have h3 := row real (⟨2,8,6,7,5⟩ : Frame) (by decide)
  change v 2+v 3-v 1-v 3 = v 8+v 1-v 3-v 3 at h3
  have h4 := row real (⟨3,7,5,8,1⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 2 = v 8+v 1-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-3:ℝ)*h2 + (2:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-4:ℝ)*h2 + (5:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-1:ℝ)*h2 + (3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (7:ℝ)*h1 + (1:ℝ)*h2 + (-10:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-2:ℝ)*h2 + (-1:ℝ)*h3 + (7:ℝ)*h4

theorem pattern139 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6e36dd71bb21282250443241408 f v) :
    Agrees v [4,1,7,3,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 1-v 2 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,3,6,3⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,6,4⟩ : Frame) (by decide)
  change v 2+v 1-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,3,6,8⟩ : Frame) (by decide)
  change v 1+v 1-v 3-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,2,7,8,4⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 3 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-2:ℝ)*h1 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-2:ℝ)*h1 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (2:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h1

theorem pattern140 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6e36dd71bb2040840a443011408 f v) :
    Agrees v [1,4,7,3,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,8,2⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,3,8,3⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,3,8,4⟩ : Frame) (by decide)
  change v 2+v 1-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,3,8,6⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,1,3,8,7⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 3 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-4:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-5:ℝ)*h1 + (-1:ℝ)*h3 + (2:ℝ)*h4

end Erdos132.NineRationalSpectra05
#print axioms Erdos132.NineRationalSpectra05.pattern131
#print axioms Erdos132.NineRationalSpectra05.pattern132
#print axioms Erdos132.NineRationalSpectra05.pattern134
#print axioms Erdos132.NineRationalSpectra05.pattern135
#print axioms Erdos132.NineRationalSpectra05.pattern137
#print axioms Erdos132.NineRationalSpectra05.pattern138
#print axioms Erdos132.NineRationalSpectra05.pattern139
#print axioms Erdos132.NineRationalSpectra05.pattern140
