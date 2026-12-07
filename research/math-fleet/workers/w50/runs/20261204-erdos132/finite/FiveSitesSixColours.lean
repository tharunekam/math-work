import PatternSoundness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 0
set_option maxRecDepth 16000


/-! Data from alonamit1729/planar-distance-sets, commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. -/
namespace Erdos132.CompactPattern.P0_1_2_2_3_4_3_5_3_2
open Erdos132.PlanarGram Erdos132.MixedGram Erdos132.PatternSoundness

def colours : Fin 5 → Fin 5 → Fin 6 :=
  ![![0, 0, 1, 2, 2], ![0, 0, 3, 4, 3], ![1, 3, 0, 5, 3], ![2, 4, 5, 0, 2], ![2, 3, 3, 2, 0]]

noncomputable def terms (x : Fin 6 → ℝ) : List (ℝ × MinorIndex (Fin 5)) :=
  [((1 * x 2), ⟨0, ![1, 2, 4], ![1, 2, 4]⟩),
   (((-1) * x 3), ⟨0, ![1, 3, 4], ![1, 3, 4]⟩),
   (((-1) * x 3), ⟨0, ![2, 3, 4], ![2, 3, 4]⟩),
   ((1 * x 2), ⟨1, ![2, 3, 4], ![2, 3, 4]⟩)]

theorem impossible (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 6 → ℝ) (hx : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colours i j)) : False := by
  have nz0 := colour_ne_zero p hp colours x edge (by decide) 2
  have nz1 := colour_ne_zero p hp colours x edge (by decide) 3
  have nz2 : x 0 - x 5 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 6) ≠ 5))
  have nz3 : x 1 - x 4 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (1 : Fin 6) ≠ 4))
  apply excludes_pattern p colours x edge (terms x) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) nz0) nz1) nz2) nz3)
  change _ = (1 * x 2) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 3) * (x 2 + x 1 - x 3)) -
      (x 0 + x 1 - x 3) * ((x 1 + x 0 - x 3) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 3) * (x 2 + x 0 - x 3)) +
      (x 0 + x 2 - x 3) * ((x 1 + x 0 - x 3) * (x 2 + x 1 - x 3) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 3))) + (((-1) * x 3) * ((x 0 + x 0 - 0) * ((x 2 + x 2 - 0) * (x 2 + x 2 - 0) - (x 2 + x 2 - x 2) * (x 2 + x 2 - x 2)) -
      (x 0 + x 2 - x 4) * ((x 2 + x 0 - x 4) * (x 2 + x 2 - 0) - (x 2 + x 2 - x 2) * (x 2 + x 0 - x 3)) +
      (x 0 + x 2 - x 3) * ((x 2 + x 0 - x 4) * (x 2 + x 2 - x 2) - (x 2 + x 2 - 0) * (x 2 + x 0 - x 3))) + (((-1) * x 3) * ((x 1 + x 1 - 0) * ((x 2 + x 2 - 0) * (x 2 + x 2 - 0) - (x 2 + x 2 - x 2) * (x 2 + x 2 - x 2)) -
      (x 1 + x 2 - x 5) * ((x 2 + x 1 - x 5) * (x 2 + x 2 - 0) - (x 2 + x 2 - x 2) * (x 2 + x 1 - x 3)) +
      (x 1 + x 2 - x 3) * ((x 2 + x 1 - x 5) * (x 2 + x 2 - x 2) - (x 2 + x 2 - 0) * (x 2 + x 1 - x 3))) + ((1 * x 2) * ((x 3 + x 3 - 0) * ((x 4 + x 4 - 0) * (x 3 + x 3 - 0) - (x 4 + x 3 - x 2) * (x 3 + x 4 - x 2)) -
      (x 3 + x 4 - x 5) * ((x 4 + x 3 - x 5) * (x 3 + x 3 - 0) - (x 4 + x 3 - x 2) * (x 3 + x 3 - x 3)) +
      (x 3 + x 3 - x 3) * ((x 4 + x 3 - x 5) * (x 3 + x 4 - x 2) - (x 4 + x 4 - 0) * (x 3 + x 3 - x 3))) + (0))))
  ring

end Erdos132.CompactPattern.P0_1_2_2_3_4_3_5_3_2

#print axioms Erdos132.CompactPattern.P0_1_2_2_3_4_3_5_3_2.impossible

/-! Data from alonamit1729/planar-distance-sets, commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. -/
namespace Erdos132.CompactPattern.P0_1_2_3_2_1_4_5_3_4
open Erdos132.PlanarGram Erdos132.MixedGram Erdos132.PatternSoundness

def colours : Fin 5 → Fin 5 → Fin 6 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 2, 1, 4], ![1, 2, 0, 5, 3], ![2, 1, 5, 0, 4], ![3, 4, 3, 4, 0]]

noncomputable def terms : List (ℝ × MinorIndex (Fin 5)) :=
  [((1), ⟨0, ![1, 2, 3], ![1, 2, 3]⟩),
   (((-1)), ⟨0, ![1, 2, 4], ![1, 2, 4]⟩),
   ((1), ⟨0, ![1, 3, 4], ![1, 3, 4]⟩),
   ((1), ⟨0, ![2, 3, 4], ![2, 3, 4]⟩),
   (((-1)), ⟨1, ![2, 3, 4], ![2, 3, 4]⟩),
   ((2), ⟨0, ![1, 2, 3], ![1, 3, 4]⟩),
   (((-2)), ⟨0, ![1, 2, 3], ![2, 3, 4]⟩)]

theorem impossible (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 6 → ℝ) (hx : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colours i j)) : False := by
  have nz0 := colour_ne_zero p hp colours x edge (by decide) 1
  have nz1 : x 0 - x 5 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 6) ≠ 5))
  have nz2 : x 3 - x 4 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (3 : Fin 6) ≠ 4))
  apply excludes_pattern p colours x edge terms (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) nz0) nz1) nz2)
  change _ = (1) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 1 - x 5)) -
      (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 0 - x 1)) +
      (x 0 + x 2 - x 1) * ((x 1 + x 0 - x 2) * (x 2 + x 1 - x 5) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 1))) + (((-1)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 3) * (x 3 + x 1 - x 3)) -
      (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 3) * (x 3 + x 0 - x 4)) +
      (x 0 + x 3 - x 4) * ((x 1 + x 0 - x 2) * (x 3 + x 1 - x 3) - (x 1 + x 1 - 0) * (x 3 + x 0 - x 4))) + ((1) * ((x 0 + x 0 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 2 - x 4)) -
      (x 0 + x 2 - x 1) * ((x 2 + x 0 - x 1) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 0 - x 4)) +
      (x 0 + x 3 - x 4) * ((x 2 + x 0 - x 1) * (x 3 + x 2 - x 4) - (x 2 + x 2 - 0) * (x 3 + x 0 - x 4))) + ((1) * ((x 1 + x 1 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 2 - x 4)) -
      (x 1 + x 2 - x 5) * ((x 2 + x 1 - x 5) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 4) * (x 3 + x 1 - x 3)) +
      (x 1 + x 3 - x 3) * ((x 2 + x 1 - x 5) * (x 3 + x 2 - x 4) - (x 2 + x 2 - 0) * (x 3 + x 1 - x 3))) + (((-1)) * ((x 2 + x 2 - 0) * ((x 1 + x 1 - 0) * (x 4 + x 4 - 0) - (x 1 + x 4 - x 4) * (x 4 + x 1 - x 4)) -
      (x 2 + x 1 - x 5) * ((x 1 + x 2 - x 5) * (x 4 + x 4 - 0) - (x 1 + x 4 - x 4) * (x 4 + x 2 - x 3)) +
      (x 2 + x 4 - x 3) * ((x 1 + x 2 - x 5) * (x 4 + x 1 - x 4) - (x 1 + x 1 - 0) * (x 4 + x 2 - x 3))) + ((2) * ((x 0 + x 0 - 0) * ((x 1 + x 2 - x 5) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 3) * (x 2 + x 2 - 0)) -
      (x 0 + x 2 - x 1) * ((x 1 + x 0 - x 2) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 3) * (x 2 + x 0 - x 1)) +
      (x 0 + x 3 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 0 - x 1))) + (((-2)) * ((x 0 + x 1 - x 2) * ((x 1 + x 2 - x 5) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 3) * (x 2 + x 2 - 0)) -
      (x 0 + x 2 - x 1) * ((x 1 + x 1 - 0) * (x 2 + x 3 - x 4) - (x 1 + x 3 - x 3) * (x 2 + x 1 - x 5)) +
      (x 0 + x 3 - x 4) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 1 - x 5))) + (0)))))))
  ring

end Erdos132.CompactPattern.P0_1_2_3_2_1_4_5_3_4

#print axioms Erdos132.CompactPattern.P0_1_2_3_2_1_4_5_3_4.impossible

/-! Data from alonamit1729/planar-distance-sets, commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. -/
namespace Erdos132.CompactPattern.P0_1_2_3_2_4_3_5_3_3
open Erdos132.PlanarGram Erdos132.MixedGram Erdos132.PatternSoundness

def colours : Fin 5 → Fin 5 → Fin 6 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 2, 4, 3], ![1, 2, 0, 5, 3], ![2, 4, 5, 0, 3], ![3, 3, 3, 3, 0]]

noncomputable def terms : List (ℝ × MinorIndex (Fin 5)) :=
  [(((-1)), ⟨0, ![1, 2, 3], ![1, 2, 3]⟩),
   (((-2)), ⟨0, ![1, 2, 3], ![1, 3, 4]⟩),
   ((2), ⟨0, ![1, 2, 3], ![2, 3, 4]⟩)]

theorem impossible (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 6 → ℝ) (hx : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colours i j)) : False := by
  have nz0 := colour_ne_zero p hp colours x edge (by decide) 2
  have nz1 : x 0 - x 5 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 6) ≠ 5))
  have nz2 : x 1 - x 4 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (1 : Fin 6) ≠ 4))
  apply excludes_pattern p colours x edge terms (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) nz0) nz1) nz2)
  change _ = ((-1)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 1 - x 5)) -
      (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 0 - x 4)) +
      (x 0 + x 2 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 1 - x 5) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 4))) + (((-2)) * ((x 0 + x 0 - 0) * ((x 1 + x 2 - x 5) * (x 2 + x 3 - x 3) - (x 1 + x 3 - x 3) * (x 2 + x 2 - 0)) -
      (x 0 + x 2 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 3 - x 3) - (x 1 + x 3 - x 3) * (x 2 + x 0 - x 4)) +
      (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 0 - x 4))) + ((2) * ((x 0 + x 1 - x 2) * ((x 1 + x 2 - x 5) * (x 2 + x 3 - x 3) - (x 1 + x 3 - x 3) * (x 2 + x 2 - 0)) -
      (x 0 + x 2 - x 4) * ((x 1 + x 1 - 0) * (x 2 + x 3 - x 3) - (x 1 + x 3 - x 3) * (x 2 + x 1 - x 5)) +
      (x 0 + x 3 - x 3) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 1 - x 5))) + (0)))
  ring

end Erdos132.CompactPattern.P0_1_2_3_2_4_3_5_3_3

#print axioms Erdos132.CompactPattern.P0_1_2_3_2_4_3_5_3_3.impossible

/-! Data from alonamit1729/planar-distance-sets, commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. -/
namespace Erdos132.CompactPattern.P0_1_2_3_2_4_3_5_5_5
open Erdos132.PlanarGram Erdos132.MixedGram Erdos132.PatternSoundness

def colours : Fin 5 → Fin 5 → Fin 6 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 2, 4, 3], ![1, 2, 0, 5, 5], ![2, 4, 5, 0, 5], ![3, 3, 5, 5, 0]]

noncomputable def terms : List (ℝ × MinorIndex (Fin 5)) :=
  [(((-1)), ⟨0, ![1, 2, 3], ![1, 2, 3]⟩),
   ((1), ⟨0, ![1, 2, 4], ![1, 2, 4]⟩),
   (((-1)), ⟨0, ![1, 3, 4], ![1, 3, 4]⟩),
   (((-1)), ⟨0, ![2, 3, 4], ![2, 3, 4]⟩),
   ((1), ⟨1, ![2, 3, 4], ![2, 3, 4]⟩),
   (((-2)), ⟨0, ![1, 2, 3], ![1, 3, 4]⟩),
   ((2), ⟨0, ![1, 2, 3], ![2, 3, 4]⟩)]

theorem impossible (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 6 → ℝ) (hx : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colours i j)) : False := by
  have nz0 := colour_ne_zero p hp colours x edge (by decide) 5
  have nz1 : x 0 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 6) ≠ 3))
  have nz2 : x 1 - x 4 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (1 : Fin 6) ≠ 4))
  apply excludes_pattern p colours x edge terms (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) nz0) nz1) nz2)
  change _ = ((-1)) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 1 - x 5)) -
      (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 0 - x 4)) +
      (x 0 + x 2 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 1 - x 5) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 4))) + ((1) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 5) * (x 3 + x 1 - x 5)) -
      (x 0 + x 1 - x 2) * ((x 1 + x 0 - x 2) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 5) * (x 3 + x 0 - x 3)) +
      (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 2) * (x 3 + x 1 - x 5) - (x 1 + x 1 - 0) * (x 3 + x 0 - x 3))) + (((-1)) * ((x 0 + x 0 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 5) * (x 3 + x 2 - x 5)) -
      (x 0 + x 2 - x 4) * ((x 2 + x 0 - x 4) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 5) * (x 3 + x 0 - x 3)) +
      (x 0 + x 3 - x 3) * ((x 2 + x 0 - x 4) * (x 3 + x 2 - x 5) - (x 2 + x 2 - 0) * (x 3 + x 0 - x 3))) + (((-1)) * ((x 1 + x 1 - 0) * ((x 2 + x 2 - 0) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 5) * (x 3 + x 2 - x 5)) -
      (x 1 + x 2 - x 5) * ((x 2 + x 1 - x 5) * (x 3 + x 3 - 0) - (x 2 + x 3 - x 5) * (x 3 + x 1 - x 5)) +
      (x 1 + x 3 - x 5) * ((x 2 + x 1 - x 5) * (x 3 + x 2 - x 5) - (x 2 + x 2 - 0) * (x 3 + x 1 - x 5))) + ((1) * ((x 2 + x 2 - 0) * ((x 4 + x 4 - 0) * (x 3 + x 3 - 0) - (x 4 + x 3 - x 5) * (x 3 + x 4 - x 5)) -
      (x 2 + x 4 - x 5) * ((x 4 + x 2 - x 5) * (x 3 + x 3 - 0) - (x 4 + x 3 - x 5) * (x 3 + x 2 - x 5)) +
      (x 2 + x 3 - x 5) * ((x 4 + x 2 - x 5) * (x 3 + x 4 - x 5) - (x 4 + x 4 - 0) * (x 3 + x 2 - x 5))) + (((-2)) * ((x 0 + x 0 - 0) * ((x 1 + x 2 - x 5) * (x 2 + x 3 - x 5) - (x 1 + x 3 - x 5) * (x 2 + x 2 - 0)) -
      (x 0 + x 2 - x 4) * ((x 1 + x 0 - x 2) * (x 2 + x 3 - x 5) - (x 1 + x 3 - x 5) * (x 2 + x 0 - x 4)) +
      (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 2) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 0 - x 4))) + ((2) * ((x 0 + x 1 - x 2) * ((x 1 + x 2 - x 5) * (x 2 + x 3 - x 5) - (x 1 + x 3 - x 5) * (x 2 + x 2 - 0)) -
      (x 0 + x 2 - x 4) * ((x 1 + x 1 - 0) * (x 2 + x 3 - x 5) - (x 1 + x 3 - x 5) * (x 2 + x 1 - x 5)) +
      (x 0 + x 3 - x 3) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 5) * (x 2 + x 1 - x 5))) + (0)))))))
  ring

end Erdos132.CompactPattern.P0_1_2_3_2_4_3_5_5_5

#print axioms Erdos132.CompactPattern.P0_1_2_3_2_4_3_5_5_5.impossible

/-! Data from alonamit1729/planar-distance-sets, commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. -/
namespace Erdos132.CompactPattern.P0_1_2_3_4_2_3_2_3_5
open Erdos132.PlanarGram Erdos132.MixedGram Erdos132.PatternSoundness

def colours : Fin 5 → Fin 5 → Fin 6 :=
  ![![0, 0, 1, 2, 3], ![0, 0, 4, 2, 3], ![1, 4, 0, 2, 3], ![2, 2, 2, 0, 5], ![3, 3, 3, 5, 0]]

noncomputable def terms (x : Fin 6 → ℝ) : List (ℝ × MinorIndex (Fin 5)) :=
  [((1 * x 2 + (-1) * x 5), ⟨0, ![1, 2, 3], ![1, 2, 3]⟩),
   ((1 * x 2), ⟨0, ![1, 2, 4], ![1, 2, 4]⟩),
   (((-2) * x 2), ⟨0, ![1, 2, 3], ![1, 2, 4]⟩)]

theorem impossible (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 6 → ℝ) (hx : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colours i j)) : False := by
  have nz0 := colour_ne_zero p hp colours x edge (by decide) 0
  have nz1 := colour_ne_zero p hp colours x edge (by decide) 1
  have nz2 := colour_ne_zero p hp colours x edge (by decide) 4
  have nz3 := colour_ne_zero p hp colours x edge (by decide) 5
  apply excludes_pattern p colours x edge (terms x) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) nz0) nz1) nz2) nz3)
  change _ = (1 * x 2 + (-1) * x 5) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 2) * (x 2 + x 1 - x 2)) -
      (x 0 + x 1 - x 4) * ((x 1 + x 0 - x 4) * (x 2 + x 2 - 0) - (x 1 + x 2 - x 2) * (x 2 + x 0 - x 2)) +
      (x 0 + x 2 - x 2) * ((x 1 + x 0 - x 4) * (x 2 + x 1 - x 2) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 2))) + ((1 * x 2) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 3) * (x 3 + x 1 - x 3)) -
      (x 0 + x 1 - x 4) * ((x 1 + x 0 - x 4) * (x 3 + x 3 - 0) - (x 1 + x 3 - x 3) * (x 3 + x 0 - x 3)) +
      (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 4) * (x 3 + x 1 - x 3) - (x 1 + x 1 - 0) * (x 3 + x 0 - x 3))) + (((-2) * x 2) * ((x 0 + x 0 - 0) * ((x 1 + x 1 - 0) * (x 2 + x 3 - x 5) - (x 1 + x 3 - x 3) * (x 2 + x 1 - x 2)) -
      (x 0 + x 1 - x 4) * ((x 1 + x 0 - x 4) * (x 2 + x 3 - x 5) - (x 1 + x 3 - x 3) * (x 2 + x 0 - x 2)) +
      (x 0 + x 3 - x 3) * ((x 1 + x 0 - x 4) * (x 2 + x 1 - x 2) - (x 1 + x 1 - 0) * (x 2 + x 0 - x 2))) + (0)))
  ring

end Erdos132.CompactPattern.P0_1_2_3_4_2_3_2_3_5

#print axioms Erdos132.CompactPattern.P0_1_2_3_4_2_3_2_3_5.impossible
