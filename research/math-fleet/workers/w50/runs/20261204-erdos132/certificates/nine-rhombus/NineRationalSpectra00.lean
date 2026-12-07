import NineRhombus

namespace Erdos132.NineRationalSpectra00
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern002 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xadb7034c36830d14c2688489000 f v) :
    Agrees v [1,4,3,7,16,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,1,2,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨0,7,1,2,3⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 2 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,7,1,2,5⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 2 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨0,7,1,2,8⟩ : Frame) (by decide)
  change v 2+v 5-v 3-v 3 = v 8+v 2-v 0-v 0 at h3
  have h4 := row real (⟨5,6,7,8,0⟩ : Frame) (by decide)
  change v 1+v 1-v 2-v 2 = v 8+v 4-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 4 = ((16:ℤ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3

theorem pattern003 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4924514d1689682058414689000 f v) :
    Agrees v [7,3,1,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,3,5,0⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 1 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨1,8,3,5,2⟩ : Frame) (by decide)
  change v 4+v 1-v 0-v 0 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨1,8,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨1,8,3,5,4⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 3 = v 8+v 1-v 2-v 2 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (5:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (2:ℝ)*h2 + (-4:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((12:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (7:ℝ)*h1 + (-8:ℝ)*h2 + (2:ℝ)*h3

theorem pattern004 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xaad32088a901812221682451000 f v) :
    Agrees v [1,4,3,9,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,1,4,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 2 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,3,1,4,2⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 2 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,3,1,4,5⟩ : Frame) (by decide)
  change v 1+v 4-v 3-v 2 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,3,1,4,7⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 0 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨1,5,2,4,8⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 3-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h1
  · change ((1:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (4:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4

theorem pattern006 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb4c01c28a6586d205a208448200 f v) :
    Agrees v [1,3,4,7,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,1,3,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 1 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,2,1,3,4⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,2,1,3,5⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 1 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,6,4,7,4⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨1,3,5,8,6⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 5 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-1:ℝ)*h1 + (2:ℝ)*h2 + (-1:ℝ)*h4

theorem pattern013 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa6d4e32130422db4ca00128a200 f v) :
    Agrees v [1,3,4,7,9,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,1,3,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 1-v 0-v 0 at h0
  have h1 := row real (⟨0,4,1,3,2⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 2 = v 8+v 1-v 0-v 0 at h1
  have h2 := row real (⟨0,4,1,3,5⟩ : Frame) (by decide)
  change v 2+v 0-v 0-v 1 = v 8+v 1-v 0-v 0 at h2
  have h3 := row real (⟨0,4,1,3,8⟩ : Frame) (by decide)
  change v 1+v 4-v 3-v 2 = v 8+v 1-v 0-v 0 at h3
  have h4 := row real (⟨0,6,4,8,5⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 5 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0
  · change ((1:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h2 + (-1:ℝ)*h4

theorem pattern015 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb55a69b6d252b0b25d69071a200 f v) :
    Agrees v [13,3,4,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,6,3,5,0⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 2 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨2,6,3,5,1⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 3 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨2,6,3,5,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨2,6,3,5,7⟩ : Frame) (by decide)
  change v 5+v 2-v 5-v 5 = v 8+v 4-v 1-v 1 at h3
  have h4 := row real (⟨3,5,7,8,0⟩ : Frame) (by decide)
  change v 0+v 2-v 4-v 3 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (10:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-7:ℝ)*h1 + (9:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h1 + (6:ℝ)*h2 + (-5:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (17:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-5:ℝ)*h1 + (12:ℝ)*h2 + (-10:ℝ)*h3 + (4:ℝ)*h4

theorem pattern020 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4924d46d35134a08c08a58c2040 f v) :
    Agrees v [7,9,1,3,4,12] := by
  have zero := diagonal real
  have h0 := row real (⟨1,2,3,5,0⟩ : Frame) (by decide)
  change v 0+v 0-v 1-v 2 = v 8+v 5-v 4-v 4 at h0
  have h1 := row real (⟨1,2,3,5,3⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 5-v 4-v 4 at h1
  have h2 := row real (⟨1,2,3,5,4⟩ : Frame) (by decide)
  change v 2+v 0-v 2-v 3 = v 8+v 5-v 4-v 4 at h2
  have h3 := row real (⟨1,2,3,5,8⟩ : Frame) (by decide)
  change v 3+v 3-v 2-v 2 = v 8+v 5-v 4-v 4 at h3
  have h4 := row real (⟨2,8,6,7,4⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 4 = v 8+v 3-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (6:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-5:ℝ)*h2 + (3:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h1 + (-2:ℝ)*h2 + (-3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (8:ℝ)*h1 + (-6:ℝ)*h2 + (-9:ℝ)*h3 + (-6:ℝ)*h4

theorem pattern021 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6e36dd71bb2029101021308a040 f v) :
    Agrees v [1,4,7,3,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,4,8,2⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 0 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,1,4,8,3⟩ : Frame) (by decide)
  change v 1+v 2-v 4-v 3 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,1,4,8,4⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,1,4,8,7⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 3 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,8,1,2,3⟩ : Frame) (by decide)
  change v 1+v 3-v 2-v 0 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4

end Erdos132.NineRationalSpectra00
#print axioms Erdos132.NineRationalSpectra00.pattern002
#print axioms Erdos132.NineRationalSpectra00.pattern003
#print axioms Erdos132.NineRationalSpectra00.pattern004
#print axioms Erdos132.NineRationalSpectra00.pattern006
#print axioms Erdos132.NineRationalSpectra00.pattern013
#print axioms Erdos132.NineRationalSpectra00.pattern015
#print axioms Erdos132.NineRationalSpectra00.pattern020
#print axioms Erdos132.NineRationalSpectra00.pattern021
