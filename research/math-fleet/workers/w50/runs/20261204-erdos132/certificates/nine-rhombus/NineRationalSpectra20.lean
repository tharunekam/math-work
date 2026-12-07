import NineRhombus

namespace Erdos132.NineRationalSpectra20
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern423 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db08351365b4d90d064a4c1688 f v) :
    Agrees v [4,7,3,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,7,1⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 2 = v 8+v 2-v 3-v 3 at h0
  have h1 := row real (⟨0,3,4,7,4⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 3 = v 8+v 2-v 3-v 3 at h1
  have h2 := row real (⟨0,3,4,7,5⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 2-v 3-v 3 at h2
  have h3 := row real (⟨2,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 3-v 0-v 2 = v 8+v 2-v 3-v 3 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h1 + (4:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h1
  · change ((4:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h1
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (-2:ℝ)*h1 + (-4:ℝ)*h2 + (8:ℝ)*h3

theorem pattern425 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d72d76bae3b4c908aca301688 f v) :
    Agrees v [9,7,13,3,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 1-v 0-v 4 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨2,8,6,7,1⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 1 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨2,8,6,7,3⟩ : Frame) (by decide)
  change v 4+v 5-v 5-v 3 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨2,8,6,7,5⟩ : Frame) (by decide)
  change v 1+v 5-v 4-v 3 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨2,8,6,7,6⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 3-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (7:ℝ)*h0 + (2:ℝ)*h2 + (-5:ℝ)*h3 + (-1:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (9:ℝ)*h1 + (-4:ℝ)*h2 + (1:ℝ)*h3 + (-7:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-3:ℝ)*h2 + (-6:ℝ)*h3 + (6:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (5:ℝ)*h2 + (-8:ℝ)*h3 + (2:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (5:ℝ)*h4

theorem pattern427 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d16916d040b4c260a1c901688 f v) :
    Agrees v [3,4,12,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,5,1⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 5 = v 8+v 2-v 1-v 1 at h0
  have h1 := row real (⟨0,3,2,5,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 2-v 1-v 1 at h1
  have h2 := row real (⟨0,3,2,5,6⟩ : Frame) (by decide)
  change v 0+v 0-v 5-v 5 = v 8+v 2-v 1-v 1 at h2
  have h3 := row real (⟨0,3,2,5,7⟩ : Frame) (by decide)
  change v 4+v 5-v 5-v 0 = v 8+v 2-v 1-v 1 at h3
  have h4 := row real (⟨0,4,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (3:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (6:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (-6:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4

theorem pattern428 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49255508d220a8c844a53809688 f v) :
    Agrees v [4,7,1,13,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨4,7,5,8,0⟩ : Frame) (by decide)
  change v 3+v 0-v 1-v 4 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨4,7,5,8,1⟩ : Frame) (by decide)
  change v 1+v 0-v 5-v 1 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨4,7,5,8,2⟩ : Frame) (by decide)
  change v 4+v 5-v 1-v 0 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨4,7,5,8,5⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h3
  have h4 := row real (⟨5,6,7,8,0⟩ : Frame) (by decide)
  change v 1+v 1-v 0-v 4 = v 8+v 5-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (4:ℝ)*h2 + (-6:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h1 + (2:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (3:ℝ)*h1 + (12:ℝ)*h2 + (-18:ℝ)*h3 + (8:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (8:ℝ)*h2 + (-10:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h1 + (2:ℝ)*h3

theorem pattern430 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xa8045b0206602ca70caa26c9688 f v) :
    Agrees v [7,1,4,3,13,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,7,8,1⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 4 = v 8+v 3-v 3-v 3 at h0
  have h1 := row real (⟨0,4,7,8,2⟩ : Frame) (by decide)
  change v 1+v 2-v 1-v 0 = v 8+v 3-v 3-v 3 at h1
  have h2 := row real (⟨0,4,7,8,5⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 0 = v 8+v 3-v 3-v 3 at h2
  have h3 := row real (⟨0,4,7,8,7⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 5 = v 8+v 3-v 3-v 3 at h3
  have h4 := row real (⟨0,5,2,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (1:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-3:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (3:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((13:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h1 + (9:ℝ)*h2 + (-7:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern432 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x91472251464b48889c654509688 f v) :
    Agrees v [9,7,3,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,8,2⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 3 = v 8+v 0-v 2-v 2 at h0
  have h1 := row real (⟨0,1,3,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 0-v 2-v 2 at h1
  have h2 := row real (⟨0,1,3,8,4⟩ : Frame) (by decide)
  change v 3+v 1-v 1-v 4 = v 8+v 0-v 2-v 2 at h2
  have h3 := row real (⟨4,6,5,8,0⟩ : Frame) (by decide)
  change v 3+v 1-v 1-v 2 = v 8+v 2-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (9:ℝ)*h0 + (-8:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1
  · change ((9:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (6:ℝ)*h2 + (3:ℝ)*h3
  · change ((9:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h1 + (-3:ℝ)*h2 + (3:ℝ)*h3

theorem pattern434 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x924804520512109a1434c051688 f v) :
    Agrees v [3,7,4,12,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,3,6,1⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,4,3,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 5-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,4,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,4,3,6,5⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 0 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨3,7,5,8,2⟩ : Frame) (by decide)
  change v 5+v 0-v 1-v 2 = v 8+v 0-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (-2:ℝ)*h2 + (6:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (1:ℝ)*h2 + (3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((12:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-9:ℝ)*h1 + (9:ℝ)*h3 + (-6:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h1 + (-3:ℝ)*h2 + (9:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern436 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x54542941500988da41311688 f v) :
    Agrees v [1,7,4,12,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,3,6,1⟩ : Frame) (by decide)
  change v 0+v 1-v 0-v 5 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,4,3,6,2⟩ : Frame) (by decide)
  change v 1+v 1-v 4-v 0 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,4,3,6,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,4,3,6,7⟩ : Frame) (by decide)
  change v 4+v 5-v 1-v 0 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 1-v 2-v 4 = v 8+v 5-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (-3:ℝ)*h2 + (-1:ℝ)*h3 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((12:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (3:ℝ)*h1 + (-4:ℝ)*h2 + (-3:ℝ)*h3 + (-6:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (2:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (-4:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h4

end Erdos132.NineRationalSpectra20
#print axioms Erdos132.NineRationalSpectra20.pattern423
#print axioms Erdos132.NineRationalSpectra20.pattern425
#print axioms Erdos132.NineRationalSpectra20.pattern427
#print axioms Erdos132.NineRationalSpectra20.pattern428
#print axioms Erdos132.NineRationalSpectra20.pattern430
#print axioms Erdos132.NineRationalSpectra20.pattern432
#print axioms Erdos132.NineRationalSpectra20.pattern434
#print axioms Erdos132.NineRationalSpectra20.pattern436
