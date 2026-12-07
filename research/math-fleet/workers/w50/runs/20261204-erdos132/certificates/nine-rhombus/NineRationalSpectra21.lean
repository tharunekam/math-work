import NineRhombus

namespace Erdos132.NineRationalSpectra21
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern439 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x90c965861324909b54651b11688 f v) :
    Agrees v [12,3,7,9,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,2,5,1⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 3 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,4,2,5,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,4,2,5,3⟩ : Frame) (by decide)
  change v 2+v 4-v 5-v 4 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨0,4,2,5,7⟩ : Frame) (by decide)
  change v 4+v 5-v 4-v 4 = v 8+v 3-v 1-v 1 at h3
  have h4 := row real (⟨2,4,6,8,3⟩ : Frame) (by decide)
  change v 5+v 4-v 1-v 4 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (6:ℝ)*h1
  · change ((12:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-6:ℝ)*h1 + (12:ℝ)*h2 + (8:ℝ)*h3 + (4:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1
  · change ((12:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (6:ℝ)*h1 + (-4:ℝ)*h3 + (4:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (8:ℝ)*h3 + (4:ℝ)*h4

theorem pattern443 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d76d618b4ba0d82164a061688 f v) :
    Agrees v [4,7,13,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,4,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 1 = v 8+v 3-v 5-v 5 at h0
  have h1 := row real (⟨2,8,4,7,1⟩ : Frame) (by decide)
  change v 2+v 0-v 1-v 4 = v 8+v 3-v 5-v 5 at h1
  have h2 := row real (⟨2,8,4,7,3⟩ : Frame) (by decide)
  change v 4+v 3-v 1-v 0 = v 8+v 3-v 5-v 5 at h2
  have h3 := row real (⟨2,8,4,7,4⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 3-v 5-v 5 at h3
  have h4 := row real (⟨2,8,4,7,5⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 3 = v 8+v 3-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (4:ℝ)*h1 + (4:ℝ)*h2 + (-10:ℝ)*h3 + (8:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h2 + (-6:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h3

theorem pattern449 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92045031411441411464a521688 f v) :
    Agrees v [4,7,3,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,3,8,1⟩ : Frame) (by decide)
  change v 0+v 1-v 1-v 4 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,4,3,8,2⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 4 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,4,3,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,8,6,7,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 2 = v 8+v 2-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (4:ℝ)*h1 + (-2:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h2 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (1:ℝ)*h3

theorem pattern461 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da2900d02065d4456cb70a688 f v) :
    Agrees v [3,4,13,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨3,4,5,6,0⟩ : Frame) (by decide)
  change v 2+v 3-v 2-v 1 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨3,4,5,6,1⟩ : Frame) (by decide)
  change v 1+v 3-v 3-v 5 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨3,4,5,6,2⟩ : Frame) (by decide)
  change v 2+v 5-v 3-v 1 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨3,4,5,6,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h3
  have h4 := row real (⟨5,6,7,8,0⟩ : Frame) (by decide)
  change v 2+v 1-v 4-v 3 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h1 + (-1:ℝ)*h2 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (4:ℝ)*h1 + (2:ℝ)*h2 + (-10:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h2 + (-4:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h3
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h1 + (-1:ℝ)*h2 + (2:ℝ)*h3 + (1:ℝ)*h4

theorem pattern462 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da69a01a89a2a4818aa812688 f v) :
    Agrees v [4,3,7,13,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 4-v 2-v 0 = v 8+v 1-v 5-v 5 at h0
  have h1 := row real (⟨2,8,5,7,1⟩ : Frame) (by decide)
  change v 2+v 2-v 4-v 0 = v 8+v 1-v 5-v 5 at h1
  have h2 := row real (⟨2,8,5,7,3⟩ : Frame) (by decide)
  change v 2+v 0-v 2-v 1 = v 8+v 1-v 5-v 5 at h2
  have h3 := row real (⟨2,8,5,7,4⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 1 = v 8+v 1-v 5-v 5 at h3
  have h4 := row real (⟨4,7,6,8,0⟩ : Frame) (by decide)
  change v 3+v 0-v 2-v 4 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h2 + (-2:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (-5:ℝ)*h2 + (6:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-10:ℝ)*h1 + (-15:ℝ)*h2 + (18:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-6:ℝ)*h1 + (-7:ℝ)*h2 + (10:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h2 + (-2:ℝ)*h3

theorem pattern464 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x30032816810c28ca80a2d2688 f v) :
    Agrees v [1,4,7,3,9] := by
  have zero := diagonal real
  have h0 := row real (⟨2,6,5,7,0⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 3 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨2,6,5,7,1⟩ : Frame) (by decide)
  change v 2+v 2-v 4-v 1 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨2,6,5,7,3⟩ : Frame) (by decide)
  change v 4+v 3-v 2-v 1 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨2,6,5,7,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-2:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-5:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h3
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (1:ℝ)*h1 + (2:ℝ)*h2 + (-7:ℝ)*h3

theorem pattern473 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x90472461c4a3022a2c68a09a688 f v) :
    Agrees v [4,13,7,3,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨3,8,4,7,0⟩ : Frame) (by decide)
  change v 2+v 0-v 3-v 2 = v 8+v 3-v 4-v 4 at h0
  have h1 := row real (⟨3,8,4,7,1⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 5 = v 8+v 3-v 4-v 4 at h1
  have h2 := row real (⟨3,8,4,7,2⟩ : Frame) (by decide)
  change v 5+v 3-v 2-v 0 = v 8+v 3-v 4-v 4 at h2
  have h3 := row real (⟨3,8,4,7,4⟩ : Frame) (by decide)
  change v 4+v 4-v 8-v 4 = v 8+v 3-v 4-v 4 at h3
  have h4 := row real (⟨3,8,4,7,5⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 3 = v 8+v 3-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (4:ℝ)*h1 + (4:ℝ)*h2 + (-10:ℝ)*h3 + (8:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-2:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (2:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h2 + (-6:ℝ)*h3 + (4:ℝ)*h4

theorem pattern475 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d42d56aa82b5801ca9911a688 f v) :
    Agrees v [4,13,3,7,9,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,5,1⟩ : Frame) (by decide)
  change v 0+v 3-v 3-v 5 = v 8+v 4-v 2-v 2 at h0
  have h1 := row real (⟨0,7,3,5,2⟩ : Frame) (by decide)
  change v 1+v 5-v 0-v 3 = v 8+v 4-v 2-v 2 at h1
  have h2 := row real (⟨0,7,3,5,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 4-v 2-v 2 at h2
  have h3 := row real (⟨0,7,3,5,4⟩ : Frame) (by decide)
  change v 3+v 5-v 0-v 5 = v 8+v 4-v 2-v 2 at h3
  have h4 := row real (⟨2,8,6,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 3-v 4 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (7:ℝ)*h1 + (-9:ℝ)*h2 + (4:ℝ)*h3 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h2 + (4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (1:ℝ)*h4

end Erdos132.NineRationalSpectra21
#print axioms Erdos132.NineRationalSpectra21.pattern439
#print axioms Erdos132.NineRationalSpectra21.pattern443
#print axioms Erdos132.NineRationalSpectra21.pattern449
#print axioms Erdos132.NineRationalSpectra21.pattern461
#print axioms Erdos132.NineRationalSpectra21.pattern462
#print axioms Erdos132.NineRationalSpectra21.pattern464
#print axioms Erdos132.NineRationalSpectra21.pattern473
#print axioms Erdos132.NineRationalSpectra21.pattern475
