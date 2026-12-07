import NineRhombus

namespace Erdos132.NineRationalSpectra01
open Erdos132.NineRhombus (Site Realizes Frame row diagonal Agrees)
open Erdos132.RhombusPolarization (Plane)
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem pattern024 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x8a44a82050610c900960a240240 f v) :
    Agrees v [1,-1,4,5,-4,-5] := by
  have zero := diagonal real
  have h0 := row real (⟨0,1,3,7,2⟩ : Frame) (by decide)
  change v 0+v 2-v 0-v 0 = v 8+v 0-v 1-v 1 at h0
  have h1 := row real (⟨0,1,3,7,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 5 = v 8+v 0-v 1-v 1 at h1
  have h2 := row real (⟨0,1,3,7,4⟩ : Frame) (by decide)
  change v 1+v 0-v 4-v 0 = v 8+v 0-v 1-v 1 at h2
  have h3 := row real (⟨0,1,3,7,5⟩ : Frame) (by decide)
  change v 0+v 3-v 1-v 2 = v 8+v 0-v 1-v 1 at h3
  have h4 := row real (⟨0,3,2,6,1⟩ : Frame) (by decide)
  change v 0+v 1-v 2-v 1 = v 8+v 1-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((-1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h0 + (1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((5:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (1:ℝ)*h3 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((-4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-1:ℝ)*h2 + (3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((-5:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h4

theorem pattern025 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6db7503108482826084d1009240 f v) :
    Agrees v [1,3,7,4,9,12] := by
  have zero := diagonal real
  have h0 := row real (⟨0,3,4,5,1⟩ : Frame) (by decide)
  change v 0+v 2-v 3-v 2 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,3,4,5,2⟩ : Frame) (by decide)
  change v 0+v 3-v 2-v 0 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,3,4,5,4⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,3,4,5,6⟩ : Frame) (by decide)
  change v 1+v 4-v 1-v 5 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,8,1,2,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 1 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((9:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((12:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h2 + (-1:ℝ)*h3 + (-4:ℝ)*h4

theorem pattern027 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x6d36d06530616156434ec691240 f v) :
    Agrees v [7,4,3,1,12,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,5,3,4,1⟩ : Frame) (by decide)
  change v 0+v 2-v 5-v 3 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,5,3,4,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,5,3,4,6⟩ : Frame) (by decide)
  change v 2+v 3-v 0-v 3 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,5,3,4,8⟩ : Frame) (by decide)
  change v 3+v 3-v 2-v 2 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨5,8,6,7,6⟩ : Frame) (by decide)
  change v 3+v 3-v 8-v 2 = v 8+v 3-v 3-v 3 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (4:ℝ)*h2 + (3:ℝ)*h3 + (-2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h2 + (-3:ℝ)*h3 + (2:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 3 = ((1:ℤ):ℝ)*v 0
    linear_combination (1:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 4 = ((12:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h1 + (12:ℝ)*h2 + (9:ℝ)*h3 + (-6:ℝ)*h4
  · change ((7:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (6:ℝ)*h2 + (1:ℝ)*h3 + (-3:ℝ)*h4

theorem pattern030 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da69169a084cd4116ac0d2240 f v) :
    Agrees v [4,3,7,9,12,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,4,1⟩ : Frame) (by decide)
  change v 0+v 2-v 5-v 2 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,7,3,4,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,7,3,4,5⟩ : Frame) (by decide)
  change v 2+v 5-v 0-v 5 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨0,8,1,2,1⟩ : Frame) (by decide)
  change v 0+v 0-v 8-v 4 = v 8+v 0-v 0-v 0 at h3
  have h4 := row real (⟨0,8,1,2,5⟩ : Frame) (by decide)
  change v 2+v 5-v 3-v 1 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((4:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (1:ℝ)*h1 + (1:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2 + (-1:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (3:ℝ)*h2 + (-3:ℝ)*h4
  · change ((4:ℤ):ℝ)*v 4 = ((12:ℤ):ℝ)*v 0
    linear_combination (-4:ℝ)*h3
  · change ((4:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (3:ℝ)*h1 + (-1:ℝ)*h2 + (1:ℝ)*h4

theorem pattern044 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da69969b09b6286cb118d2240 f v) :
    Agrees v [13,3,7,9,4,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,4,1⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,7,3,4,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,7,3,4,5⟩ : Frame) (by decide)
  change v 2+v 5-v 4-v 5 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨0,7,3,4,8⟩ : Frame) (by decide)
  change v 4+v 5-v 5-v 5 = v 8+v 3-v 1-v 1 at h3
  have h4 := row real (⟨1,8,5,7,0⟩ : Frame) (by decide)
  change v 0+v 4-v 2-v 3 = v 8+v 1-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (10:ℝ)*h1 + (-3:ℝ)*h2 + (-4:ℝ)*h3 + (-1:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((7:ℤ):ℝ)*v 0
    linear_combination (-9:ℝ)*h0 + (6:ℝ)*h1 + (6:ℝ)*h2 + (-5:ℝ)*h3 + (2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (17:ℝ)*h1 + (-9:ℝ)*h2 + (-12:ℝ)*h3 + (-3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((4:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (9:ℝ)*h1 + (-4:ℝ)*h2 + (-1:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-5:ℝ)*h0 + (12:ℝ)*h1 + (-1:ℝ)*h2 + (-10:ℝ)*h3 + (4:ℝ)*h4

theorem pattern058 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0xb6da9536a34ab4a95531191a240 f v) :
    Agrees v [13,4,3,12,7,1] := by
  have zero := diagonal real
  have h0 := row real (⟨0,6,3,4,1⟩ : Frame) (by decide)
  change v 0+v 5-v 2-v 4 = v 8+v 3-v 1-v 1 at h0
  have h1 := row real (⟨0,6,3,4,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 3-v 1-v 1 at h1
  have h2 := row real (⟨0,6,3,4,5⟩ : Frame) (by decide)
  change v 2+v 2-v 5-v 5 = v 8+v 3-v 1-v 1 at h2
  have h3 := row real (⟨0,6,3,4,7⟩ : Frame) (by decide)
  change v 4+v 5-v 2-v 5 = v 8+v 3-v 1-v 1 at h3
  have h4 := row real (⟨1,7,6,8,0⟩ : Frame) (by decide)
  change v 0+v 4-v 3-v 4 = v 8+v 2-v 5-v 5 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((13:ℤ):ℝ)*v 1 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (9:ℝ)*h1 + (-3:ℝ)*h2 + (-2:ℝ)*h3 + (-2:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 2 = ((3:ℤ):ℝ)*v 0
    linear_combination (-8:ℝ)*h0 + (10:ℝ)*h1 + (1:ℝ)*h2 + (-8:ℝ)*h3 + (5:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 3 = ((12:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (14:ℝ)*h1 + (-9:ℝ)*h2 + (-6:ℝ)*h3 + (-6:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-10:ℝ)*h0 + (6:ℝ)*h1 + (-2:ℝ)*h2 + (3:ℝ)*h3 + (3:ℝ)*h4
  · change ((13:ℤ):ℝ)*v 5 = ((1:ℤ):ℝ)*v 0
    linear_combination (-7:ℝ)*h0 + (12:ℝ)*h1 + (-4:ℝ)*h2 + (-7:ℝ)*h3 + (6:ℝ)*h4

theorem pattern059 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x9088a405172850b080251048440 f v) :
    Agrees v [1,3,4,9,7,13] := by
  have zero := diagonal real
  have h0 := row real (⟨0,7,3,6,1⟩ : Frame) (by decide)
  change v 0+v 0-v 2-v 0 = v 8+v 1-v 1-v 1 at h0
  have h1 := row real (⟨0,7,3,6,2⟩ : Frame) (by decide)
  change v 0+v 2-v 0-v 4 = v 8+v 1-v 1-v 1 at h1
  have h2 := row real (⟨0,7,3,6,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 3 = v 8+v 1-v 1-v 1 at h2
  have h3 := row real (⟨0,7,3,6,4⟩ : Frame) (by decide)
  change v 2+v 4-v 5-v 0 = v 8+v 1-v 1-v 1 at h3
  have h4 := row real (⟨0,8,2,5,1⟩ : Frame) (by decide)
  change v 0+v 2-v 1-v 1 = v 8+v 0-v 0-v 0 at h4
  simp only [zero] at h0 h1 h2 h3 h4
  intro i
  change Fin 6 at i
  fin_cases i
  · rfl
  · change ((1:ℤ):ℝ)*v 1 = ((3:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 2 = ((4:ℤ):ℝ)*v 0
    linear_combination (-2:ℝ)*h0 + (-1:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 3 = ((9:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h2 + (-3:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 4 = ((7:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-1:ℝ)*h1 + (-2:ℝ)*h4
  · change ((1:ℤ):ℝ)*v 5 = ((13:ℤ):ℝ)*v 0
    linear_combination (-6:ℝ)*h0 + (-1:ℝ)*h1 + (-1:ℝ)*h3 + (-4:ℝ)*h4

theorem pattern060 (f : Site ↪ Plane) (v : ℕ → ℝ) (real : Realizes 0x24932164c2c18cb8cc8408c8440 f v) :
    Agrees v [7,1,9,4,3] := by
  have zero := diagonal real
  have h0 := row real (⟨0,8,3,6,1⟩ : Frame) (by decide)
  change v 0+v 3-v 0-v 4 = v 8+v 4-v 1-v 1 at h0
  have h1 := row real (⟨0,8,3,6,2⟩ : Frame) (by decide)
  change v 0+v 1-v 4-v 3 = v 8+v 4-v 1-v 1 at h1
  have h2 := row real (⟨0,8,3,6,3⟩ : Frame) (by decide)
  change v 1+v 1-v 8-v 1 = v 8+v 4-v 1-v 1 at h2
  have h3 := row real (⟨0,8,3,6,4⟩ : Frame) (by decide)
  change v 2+v 4-v 0-v 3 = v 8+v 4-v 1-v 1 at h3
  simp only [zero] at h0 h1 h2 h3
  intro i
  change Fin 5 at i
  fin_cases i
  · rfl
  · change ((7:ℤ):ℝ)*v 1 = ((1:ℤ):ℝ)*v 0
    linear_combination (-1:ℝ)*h0 + (-1:ℝ)*h1 + (4:ℝ)*h2
  · change ((7:ℤ):ℝ)*v 2 = ((9:ℤ):ℝ)*v 0
    linear_combination (5:ℝ)*h0 + (-2:ℝ)*h1 + (-6:ℝ)*h2 + (7:ℝ)*h3
  · change ((7:ℤ):ℝ)*v 3 = ((4:ℤ):ℝ)*v 0
    linear_combination (3:ℝ)*h0 + (-4:ℝ)*h1 + (2:ℝ)*h2
  · change ((7:ℤ):ℝ)*v 4 = ((3:ℤ):ℝ)*v 0
    linear_combination (-3:ℝ)*h0 + (-3:ℝ)*h1 + (5:ℝ)*h2

end Erdos132.NineRationalSpectra01
#print axioms Erdos132.NineRationalSpectra01.pattern024
#print axioms Erdos132.NineRationalSpectra01.pattern025
#print axioms Erdos132.NineRationalSpectra01.pattern027
#print axioms Erdos132.NineRationalSpectra01.pattern030
#print axioms Erdos132.NineRationalSpectra01.pattern044
#print axioms Erdos132.NineRationalSpectra01.pattern058
#print axioms Erdos132.NineRationalSpectra01.pattern059
#print axioms Erdos132.NineRationalSpectra01.pattern060
