import NineRhombus

namespace Erdos132.NineRationalSpectra26
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern537 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x921961b6180d221668304044688 f v) :
    Agrees v [7,3,12,9,1,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,2,7,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 5 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,4,2,7,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,4,2,7,3⟩ : Frame) (by decide)
  change v 2+v 1-v 3-v 1 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨0,4,2,7,5⟩ : Frame) (by decide)
  change v 4+v 5-v 4-v 4 = v 8+v 3-v 1-v 1 at h3
  have h4 := row real (⟨3,7,6,8,1⟩ : Frame) (by decide)
  change v 0+v 5-v 0-v 1 = v 8+v 1-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (5:ℝ)*h1 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (6:ℝ)*h1 + (7:ℝ)*h2 + (-8:ℝ)*h3 + (-4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (8:ℝ)*h1 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (4:ℝ)*h1 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (2:ℝ)*h3 + (1:ℝ)*h4

theorem pattern538 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6db2ca65a4c2aa05089d444688 f v) :
    Agrees v [9,4,7,13,3,1] := by
  have zero := diagonal real
  have h0 := row real (⟨3,8,6,7,0⟩ : Frame) (by decide)
  change v 2+v 2-v 0-v 1 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 3+v 1-v 0-v 2 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨3,8,6,7,2⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 1 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨3,8,6,7,4⟩ : Frame) (by decide)
  change v 1+v 5-v 5-v 4 = v 8+v 4-v 5-v 5 at h3
  have h4 := row real (⟨3,8,6,7,6⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((9:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-8:ℝ)*h2 + (-3:ℝ)*h3 + (10:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-5:ℝ)*h2 + (-3:ℝ)*h3 + (4:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (9:ℝ)*h1 + (1:ℝ)*h2 + (-3:ℝ)*h3 + (-8:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h2 + (-9:ℝ)*h3 + (12:ℝ)*h4
  · change ((9:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h2 + (-3:ℝ)*h3 + (7:ℝ)*h4

theorem pattern539 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9238a4482704503a1a560084688 f v) :
    Agrees v [7,12,3,4,1,9] := by
  have zero := diagonal real
  have h0 := row real (⟨1,4,5,6,0⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 0 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨1,4,5,6,3⟩ : Frame) (by decide)
  change v 4+v 0-v 4-v 3 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨1,4,5,6,5⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨2,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 2-v 0-v 0 = v 8+v 2-v 4-v 4 at h3
  have h4 := row real (⟨2,7,6,8,1⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 2-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (2:ℝ)*h1 + (-8:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-4:ℝ)*h1 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-9:ℝ)*h1 + (8:ℝ)*h2 + (-3:ℝ)*h4

theorem pattern540 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9248618088e190030885b304688 f v) :
    Agrees v [4,3,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,2,8,1⟩ : Frame) (by decide)
  change v 0+v 3-v 3-v 4 = v 8+v 2-v 1-v 1 at h0
  have h1 := row real (⟨0,3,2,8,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 2-v 1-v 1 at h1
  have h2 := row real (⟨0,3,2,8,4⟩ : Frame) (by decide)
  change v 3+v 4-v 0-v 4 = v 8+v 2-v 1-v 1 at h2
  have h3 := row real (⟨0,8,5,7,1⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 1 = v 8+v 1-v 4-v 4 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h1 + (-3:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h3

theorem pattern541 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6c04d16d10515c308a1c904688 f v) :
    Agrees v [3,4,12,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨0,4,1,6,2⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 5 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨0,4,1,6,3⟩ : Frame) (by decide)
  change v 2+v 0-v 3-v 0 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨0,4,1,6,5⟩ : Frame) (by decide)
  change v 4+v 5-v 5-v 1 = v 8+v 3-v 0-v 0 at h3
  have h4 := row real (⟨2,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 4-v 0-v 4 = v 8+v 0-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h2
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h4

theorem pattern542 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x249208348a450589480dd744688 f v) :
    Agrees v [3,1,13,7,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,1,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨0,5,1,6,2⟩ : Frame) (by decide)
  change v 1+v 3-v 5-v 1 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,6,3⟩ : Frame) (by decide)
  change v 2+v 1-v 3-v 5 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,6,4⟩ : Frame) (by decide)
  change v 3+v 5-v 3-v 1 = v 8+v 4-v 0-v 0 at h3
  have h4 := row real (⟨3,7,5,8,0⟩ : Frame) (by decide)
  change v 2+v 5-v 4-v 3 = v 8+v 0-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-1:ℝ)*h2 + (-2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((13:ℤ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (3:ℝ)*h1 + (2:ℝ)*h2 + (4:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((7:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h2 + (1:ℝ)*h3 + (1:ℝ)*h4

theorem pattern543 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db76b61d60316c758764944688 f v) :
    Agrees v [4,13,9,1,7,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,8,5,7,0⟩ : Frame) (by decide)
  change v 0+v 4-v 4-v 5 = v 8+v 5-v 3-v 3 at h0
  have h1 := row real (⟨1,8,5,7,2⟩ : Frame) (by decide)
  change v 4+v 3-v 5-v 0 = v 8+v 5-v 3-v 3 at h1
  have h2 := row real (⟨1,8,5,7,4⟩ : Frame) (by decide)
  change v 5+v 5-v 0-v 3 = v 8+v 5-v 3-v 3 at h2
  have h3 := row real (⟨2,6,3,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 2-v 4 = v 8+v 5-v 3-v 3 at h3
  have h4 := row real (⟨3,7,6,8,0⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 4 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-15:ℝ)*h0 + (8:ℝ)*h1 + (-10:ℝ)*h2 + (4:ℝ)*h3 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (4:ℝ)*h1 + (-6:ℝ)*h2 + (4:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (2:ℝ)*h2
  · change ((4:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (4:ℝ)*h1 + (-2:ℝ)*h2
  · change ((4:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (2:ℝ)*h2

theorem pattern544 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49215042a048a5134112a20c688 f v) :
    Agrees v [3,7,1,12,9,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 4-v 0-v 0 at h0
  have h1 := row real (⟨0,5,1,7,2⟩ : Frame) (by decide)
  change v 1+v 2-v 2-v 5 = v 8+v 4-v 0-v 0 at h1
  have h2 := row real (⟨0,5,1,7,4⟩ : Frame) (by decide)
  change v 3+v 0-v 4-v 0 = v 8+v 4-v 0-v 0 at h2
  have h3 := row real (⟨0,5,1,7,6⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 2 = v 8+v 4-v 0-v 0 at h3
  have h4 := row real (⟨4,7,6,8,2⟩ : Frame) (by decide)
  change v 1+v 5-v 1-v 0 = v 8+v 0-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (3:ℝ)*h1 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h2
  · change ((3:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h3 + (1:ℝ)*h4

end Erdos132.NineRationalSpectra26
#print axioms Erdos132.NineRationalSpectra26.pattern537
#print axioms Erdos132.NineRationalSpectra26.pattern538
#print axioms Erdos132.NineRationalSpectra26.pattern539
#print axioms Erdos132.NineRationalSpectra26.pattern540
#print axioms Erdos132.NineRationalSpectra26.pattern541
#print axioms Erdos132.NineRationalSpectra26.pattern542
#print axioms Erdos132.NineRationalSpectra26.pattern543
#print axioms Erdos132.NineRationalSpectra26.pattern544
