import NineRhombus

namespace Erdos132.NineRationalSpectra31
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern618 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x92482089402a12854546342c688 f v) :
    Agrees v [3,12,4,9,1,7] := by
  have zero := diagonal real
  have h0 := row real (⟨0,2,3,8,1⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 5 = v 8+v 1-v 2-v 2 at h0
  have h1 := row real (⟨0,2,3,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 1-v 2-v 2 at h1
  have h2 := row real (⟨0,2,3,8,5⟩ : Frame) (by decide)
  change v 4+v 5-v 0-v 4 = v 8+v 1-v 2-v 2 at h2
  have h3 := row real (⟨0,2,3,8,7⟩ : Frame) (by decide)
  change v 0+v 0-v 4-v 4 = v 8+v 1-v 2-v 2 at h3
  have h4 := row real (⟨4,7,6,8,0⟩ : Frame) (by decide)
  change v 3+v 0-v 5-v 2 = v 8+v 0-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((12:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-9:ℝ)*h3 + (-6:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (1:ℝ)*h1 + (-3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (6:ℝ)*h0 + (-3:ℝ)*h1 + (3:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((7:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (-2:ℝ)*h1 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (-2:ℝ)*h4

theorem pattern619 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db62b018ae30ec104aca82c688 f v) :
    Agrees v [3,9,12,1,7,4] := by
  have zero := diagonal real
  have h0 := row real (⟨2,7,6,8,0⟩ : Frame) (by decide)
  change v 1+v 0-v 5-v 4 = v 8+v 0-v 3-v 3 at h0
  have h1 := row real (⟨2,7,6,8,1⟩ : Frame) (by decide)
  change v 2+v 0-v 4-v 4 = v 8+v 0-v 3-v 3 at h1
  have h2 := row real (⟨2,7,6,8,3⟩ : Frame) (by decide)
  change v 0+v 0-v 5-v 3 = v 8+v 0-v 3-v 3 at h2
  have h3 := row real (⟨2,7,6,8,4⟩ : Frame) (by decide)
  change v 4+v 3-v 0-v 5 = v 8+v 0-v 3-v 3 at h3
  have h4 := row real (⟨2,7,6,8,5⟩ : Frame) (by decide)
  change v 5+v 3-v 0-v 3 = v 8+v 0-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((9:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-9:ℝ)*h2 + (3:ℝ)*h3 + (-3:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (-12:ℝ)*h2 + (6:ℝ)*h3 + (-6:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h2 + (3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h2 + (1:ℝ)*h4

theorem pattern620 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x249208348a4520494181d82c688 f v) :
    Agrees v [3,1,12,9,7,4] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 3-v 0-v 0 at h0
  have h1 := row real (⟨0,4,1,7,2⟩ : Frame) (by decide)
  change v 1+v 4-v 5-v 1 = v 8+v 3-v 0-v 0 at h1
  have h2 := row real (⟨0,4,1,7,3⟩ : Frame) (by decide)
  change v 2+v 0-v 3-v 0 = v 8+v 3-v 0-v 0 at h2
  have h3 := row real (⟨0,4,1,7,5⟩ : Frame) (by decide)
  change v 4+v 5-v 4-v 1 = v 8+v 3-v 0-v 0 at h3
  have h4 := row real (⟨3,7,5,8,2⟩ : Frame) (by decide)
  change v 4+v 1-v 0-v 5 = v 8+v 0-v 1-v 1 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h1 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (3:ℝ)*h2
  · change ((3:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h1 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h3 + (1:ℝ)*h4

theorem pattern621 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9208c48206ec62d8c5945a2c688 f v) :
    Agrees v [3,13,9,4,1,7] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,1,7,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 2-v 0-v 0 at h0
  have h1 := row real (⟨0,3,1,7,2⟩ : Frame) (by decide)
  change v 1+v 4-v 5-v 3 = v 8+v 2-v 0-v 0 at h1
  have h2 := row real (⟨0,3,1,7,4⟩ : Frame) (by decide)
  change v 3+v 5-v 5-v 4 = v 8+v 2-v 0-v 0 at h2
  have h3 := row real (⟨0,3,1,7,8⟩ : Frame) (by decide)
  change v 5+v 4-v 3-v 4 = v 8+v 2-v 0-v 0 at h3
  have h4 := row real (⟨4,8,6,7,0⟩ : Frame) (by decide)
  change v 3+v 5-v 5-v 0 = v 8+v 0-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-11:ℝ)*h0 + (3:ℝ)*h1 + (5:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0
  · change ((3:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (-1:ℝ)*h2 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((7:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (2:ℝ)*h2 + (3:ℝ)*h3 + (1:ℝ)*h4

theorem pattern622 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x921b24aac2a532270d55146c688 f v) :
    Agrees v [12,4,7,9,1,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,2,7,2⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,2,7,3⟩ : Frame) (by decide)
  change v 2+v 2-v 3-v 4 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,2,7,4⟩ : Frame) (by decide)
  change v 3+v 5-v 2-v 4 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,2,7,5⟩ : Frame) (by decide)
  change v 4+v 2-v 4-v 5 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨3,8,4,7,0⟩ : Frame) (by decide)
  change v 2+v 2-v 3-v 1 = v 8+v 5-v 4-v 4 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((12:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0
  · change ((12:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (3:ℝ)*h1 + (9:ℝ)*h2 + (3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-12:ℝ)*h0 + (-3:ℝ)*h1 + (15:ℝ)*h2 + (9:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 4 = ((1:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-3:ℝ)*h1 + (3:ℝ)*h2 + (-3:ℝ)*h3 + (6:ℝ)*h4
  · change ((12:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h1 + (9:ℝ)*h2 + (-9:ℝ)*h3 + (6:ℝ)*h4

theorem pattern623 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6d455255b152ac85456446c688 f v) :
    Agrees v [13,4,3,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,3,8,1⟩ : Frame) (by decide)
  change v 0+v 5-v 4-v 1 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,4,3,8,2⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 5 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,4,3,8,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨3,8,6,7,1⟩ : Frame) (by decide)
  change v 4+v 1-v 4-v 2 = v 8+v 2-v 5-v 5 at h3
  have h4 := row real (⟨3,8,6,7,2⟩ : Frame) (by decide)
  change v 4+v 5-v 2-v 1 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (-2:ℝ)*h1 + (6:ℝ)*h2 + (7:ℝ)*h3 + (-4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-8:ℝ)*h1 + (11:ℝ)*h2 + (2:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-24:ℝ)*h1 + (20:ℝ)*h2 + (6:ℝ)*h3 + (-9:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (3:ℝ)*h1 + (4:ℝ)*h2 + (-4:ℝ)*h3 + (6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-7:ℝ)*h1 + (8:ℝ)*h2 + (5:ℝ)*h3 + (-1:ℝ)*h4

theorem pattern624 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x49205040882831445090c86c688 f v) :
    Agrees v [3,4,1,13,7,9] := by
  have zero := diagonal real
  have h0 := row real (⟨3,4,5,7,0⟩ : Frame) (by decide)
  change v 2+v 3-v 4-v 1 = v 8+v 5-v 0-v 0 at h0
  have h1 := row real (⟨3,4,5,7,1⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 2 = v 8+v 5-v 0-v 0 at h1
  have h2 := row real (⟨3,4,5,7,2⟩ : Frame) (by decide)
  change v 2+v 4-v 2-v 1 = v 8+v 5-v 0-v 0 at h2
  have h3 := row real (⟨3,4,5,7,5⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 0 = v 8+v 5-v 0-v 0 at h3
  have h4 := row real (⟨4,7,6,8,0⟩ : Frame) (by decide)
  change v 3+v 1-v 5-v 4 = v 8+v 0-v 2-v 2 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((3:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (-1:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 2 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (2:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 3 = ((13:ℤ):ℝ)*v 0
    linear_combination (2:ℝ)*h0 + (4:ℝ)*h1 + (3:ℝ)*h2 + (-10:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (3:ℝ)*h2 + (-4:ℝ)*h3 + (1:ℝ)*h4
  · change ((3:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h3

theorem pattern626 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db75d61d0ed61a02b5620ac688 f v) :
    Agrees v [4,13,7,1,9,3] := by
  have zero := diagonal real
  have h0 := row real (⟨1,3,4,7,0⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 2 = v 8+v 4-v 5-v 5 at h0
  have h1 := row real (⟨1,3,4,7,4⟩ : Frame) (by decide)
  change v 5+v 5-v 8-v 5 = v 8+v 4-v 5-v 5 at h1
  have h2 := row real (⟨1,3,4,7,5⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 3 = v 8+v 4-v 5-v 5 at h2
  have h3 := row real (⟨2,8,5,7,0⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 2 = v 8+v 5-v 3-v 3 at h3
  have h4 := row real (⟨2,8,5,7,1⟩ : Frame) (by decide)
  change v 2+v 0-v 2-v 5 = v 8+v 5-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-2:ℝ)*h1 + (4:ℝ)*h2 + (4:ℝ)*h3 + (-7:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-2:ℝ)*h1 + (4:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (2:ℝ)*h1 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 5 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (2:ℝ)*h1 + (-1:ℝ)*h4

end Erdos132.NineRationalSpectra31
#print axioms Erdos132.NineRationalSpectra31.pattern618
#print axioms Erdos132.NineRationalSpectra31.pattern619
#print axioms Erdos132.NineRationalSpectra31.pattern620
#print axioms Erdos132.NineRationalSpectra31.pattern621
#print axioms Erdos132.NineRationalSpectra31.pattern622
#print axioms Erdos132.NineRationalSpectra31.pattern623
#print axioms Erdos132.NineRationalSpectra31.pattern624
#print axioms Erdos132.NineRationalSpectra31.pattern626
