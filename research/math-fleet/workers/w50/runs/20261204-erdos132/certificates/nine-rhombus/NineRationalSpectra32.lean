import NineRhombus

namespace Erdos132.NineRationalSpectra32
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern627 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6daaa36aa51a948a43482ac688 f v) :
    Agrees v [13,4,3,9,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,4,3,7,1⟩ : Frame) (by decide)
  change v 0+v 5-v 1-v 4 = v 8+v 3-v 2-v 2 at h0
  have h1 := row real (⟨0,4,3,7,2⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 5 = v 8+v 3-v 2-v 2 at h1
  have h2 := row real (⟨0,4,3,7,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 3-v 2-v 2 at h2
  have h3 := row real (⟨0,4,3,7,5⟩ : Frame) (by decide)
  change v 4+v 5-v 1-v 5 = v 8+v 3-v 2-v 2 at h3
  have h4 := row real (⟨3,7,6,8,1⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 2 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (2:ℝ)*h1 + (6:ℝ)*h2 + (-4:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-5:ℝ)*h1 + (11:ℝ)*h2 + (-3:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-15:ℝ)*h1 + (20:ℝ)*h2 + (-9:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-3:ℝ)*h1 + (4:ℝ)*h2 + (6:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-6:ℝ)*h1 + (8:ℝ)*h2 + (-1:ℝ)*h3 + (4:ℝ)*h4

theorem pattern628 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d32d391a4c972b88b3642ac688 f v) :
    Agrees v [13,4,3,1,7,9] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,3,7,1⟩ : Frame) (by decide)
  change v 0+v 3-v 4-v 1 = v 8+v 5-v 2-v 2 at h0
  have h1 := row real (⟨0,6,3,7,2⟩ : Frame) (by decide)
  change v 1+v 4-v 4-v 3 = v 8+v 5-v 2-v 2 at h1
  have h2 := row real (⟨0,6,3,7,3⟩ : Frame) (by decide)
  change v 2+v 2-v 8-v 2 = v 8+v 5-v 2-v 2 at h2
  have h3 := row real (⟨0,6,3,7,4⟩ : Frame) (by decide)
  change v 3+v 4-v 1-v 3 = v 8+v 5-v 2-v 2 at h3
  have h4 := row real (⟨3,6,5,8,1⟩ : Frame) (by decide)
  change v 4+v 3-v 1-v 2 = v 8+v 2-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h0 + (5:ℝ)*h1 + (6:ℝ)*h2 + (-7:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-6:ℝ)*h1 + (11:ℝ)*h2 + (-2:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h1 + (8:ℝ)*h2 + (-5:ℝ)*h3 + (4:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2 + (4:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((9:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (-18:ℝ)*h1 + (20:ℝ)*h2 + (-6:ℝ)*h3 + (-3:ℝ)*h4

end Erdos132.NineRationalSpectra32
#print axioms Erdos132.NineRationalSpectra32.pattern627
#print axioms Erdos132.NineRationalSpectra32.pattern628
