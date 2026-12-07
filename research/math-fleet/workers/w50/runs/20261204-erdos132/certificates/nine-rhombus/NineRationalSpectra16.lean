import NineRhombus

namespace Erdos132.NineRationalSpectra16
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern342 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xc3a0315b029b590e1363288 f v) :
    Agrees v [1,7,13,3,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨1,3,4,7,0⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 5 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨1,3,4,7,2⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 0 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨1,3,4,7,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨1,3,4,7,6⟩ : Frame) (by decide)
  change v 1+v 0-v 5-v 0 = v 8+v 4-v 3-v 3 at h3
  have h4 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 5 = v 8+v 3-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-6:ℝ)*h2 + (5:ℝ)*h3 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (6:ℝ)*h1 + (-12:ℝ)*h2 + (9:ℝ)*h3 + (-4:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-7:ℝ)*h2 + (6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h1 + (-3:ℝ)*h2 + (2:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern343 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24934d2cd66b3680e91638c0488 f v) :
    Agrees v [7,1,13,4,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,3,4,7,0⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 3 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨1,3,4,7,2⟩ : Frame) (by decide)
  change v 3+v 0-v 0-v 1 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨1,3,4,7,4⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨3,7,5,8,0⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 4 = v 8+v 5-v 1-v 1 at h3
  have h4 := row real (⟨3,7,5,8,2⟩ : Frame) (by decide)
  change v 0+v 1-v 5-v 3 = v 8+v 5-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-13:ℝ)*h1 + (3:ℝ)*h2 + (7:ℝ)*h3 + (-9:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (3:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-9:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h4

theorem pattern347 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d36b36d2c976b0e9108818488 f v) :
    Agrees v [7,3,13,4,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,3,6,0⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 3 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨1,4,3,6,2⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 5 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨1,4,3,6,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨2,8,5,6,1⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 1 = v 8+v 1-v 5-v 5 at h3
  have h4 := row real (⟨3,6,7,8,0⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 4 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-4:ℝ)*h1 + (3:ℝ)*h2 + (-9:ℝ)*h3 + (7:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h3

theorem pattern348 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d56d52c5529688ac143818488 f v) :
    Agrees v [7,13,3,9,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,3,4,1⟩ : Frame) (by decide)
  change v 0+v 4-v 0-v 5 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,6,3,4,2⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 0 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,6,3,4,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,6,3,4,5⟩ : Frame) (by decide)
  change v 0+v 5-v 5-v 4 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨1,8,4,7,0⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 0 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (7:ℝ)*h1 + (-4:ℝ)*h2 + (-6:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (5:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (8:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h2 + (-4:ℝ)*h3 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (4:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4

theorem pattern350 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x61b28b7588d22c0350323041488 f v) :
    Agrees v [3,1,4,7,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,1,8,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 5 = v 8+v 0-v 0-v 0 at h0
  have h1 := row real (⟨0,6,1,8,2⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 2 = v 8+v 0-v 0-v 0 at h1
  have h2 := row real (⟨0,6,1,8,3⟩ : Frame) (by decide)
  change v 2+v 4-v 4-v 3 = v 8+v 0-v 0-v 0 at h2
  have h3 := row real (⟨0,6,1,8,4⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 1 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,7,2,5,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 0 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (-3:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (-3:ℝ)*h2 + (-3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0

theorem pattern360 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x4c07200080a0283a148d365a488 f v) :
    Agrees v [1,9,7,4,3,13] := by
  have zero := diagonal real
  have h0 := row real (⟨3,4,6,7,0⟩ : Frame) (by decide)
  change v 2+v 2-v 3-v 1 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨3,4,6,7,1⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 2 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨3,4,6,7,2⟩ : Frame) (by decide)
  change v 5+v 3-v 2-v 1 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨3,4,6,7,5⟩ : Frame) (by decide)
  change v 2+v 0-v 4-v 3 = v 8+v 4-v 0-v 0 at h3
  have h4 := row real (⟨3,4,6,7,6⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h3 + (-5:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h3 + (-4:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h3 + (-8:ℝ)*h4

theorem pattern370 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x914b248a4a921250a8a23b03488 f v) :
    Agrees v [7,13,3,9,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,3,4,1⟩ : Frame) (by decide)
  change v 0+v 5-v 4-v 0 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,5,3,4,2⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 5 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,5,3,4,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,5,3,4,6⟩ : Frame) (by decide)
  change v 0+v 4-v 5-v 4 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨2,8,5,6,0⟩ : Frame) (by decide)
  change v 1+v 5-v 3-v 0 = v 8+v 2-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (9:ℝ)*h1 + (-6:ℝ)*h2 + (-6:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (4:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (5:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (-1:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (-4:ℝ)*h3 + (1:ℝ)*h4

theorem pattern372 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6bb6d66961866844311a80b488 f v) :
    Agrees v [7,4,13,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,3,6,0⟩ : Frame) (by decide)
  change v 0+v 2-v 2-v 1 = v 8+v 4-v 3-v 3 at h0
  have h1 := row real (⟨1,4,3,6,3⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 4-v 3-v 3 at h1
  have h2 := row real (⟨1,4,3,6,5⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 5 = v 8+v 4-v 3-v 3 at h2
  have h3 := row real (⟨4,6,7,8,0⟩ : Frame) (by decide)
  change v 2+v 1-v 0-v 4 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨4,6,7,8,2⟩ : Frame) (by decide)
  change v 0+v 1-v 3-v 0 = v 8+v 3-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h1 + (-4:ℝ)*h2 + (7:ℝ)*h3 + (-9:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (5:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (8:ℝ)*h1 + (-6:ℝ)*h2 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h2 + (2:ℝ)*h4

end Erdos132.NineRationalSpectra16
#print axioms Erdos132.NineRationalSpectra16.pattern342
#print axioms Erdos132.NineRationalSpectra16.pattern343
#print axioms Erdos132.NineRationalSpectra16.pattern347
#print axioms Erdos132.NineRationalSpectra16.pattern348
#print axioms Erdos132.NineRationalSpectra16.pattern350
#print axioms Erdos132.NineRationalSpectra16.pattern360
#print axioms Erdos132.NineRationalSpectra16.pattern370
#print axioms Erdos132.NineRationalSpectra16.pattern372
