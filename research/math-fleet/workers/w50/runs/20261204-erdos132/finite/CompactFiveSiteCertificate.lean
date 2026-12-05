import PatternSoundness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Mixed-minor certificate for pattern 0012132322, line 76 of
`seven-distances/certificates/level5.jsonl` in alonamit1729/planar-distance-sets,
commit 2291ca086a40cbe91af37edcaaa608d5d0b4cab1. -/
namespace Erdos132.CompactFiveSiteCertificate
open Erdos132.PlanarGram Erdos132.MixedGram Erdos132.PatternSoundness

def colours : Fin 5 → Fin 5 → Fin 4 :=
  ![![0,0,0,1,2], ![0,0,1,3,2], ![0,1,0,3,2], ![1,3,3,0,2], ![2,2,2,2,0]]

noncomputable def terms : List (ℝ × MinorIndex (Fin 5)) :=
  [(-1, ⟨0, ![1,2,3], ![1,2,3]⟩), (-4, ⟨0, ![1,2,3], ![1,3,4]⟩)]

theorem impossible (p : Fin 5 → Plane) (hp : Function.Injective p)
    (x : Fin 4 → ℝ) (hx : Function.Injective x)
    (edge : ∀ i j, i < j → sqDist (p i) (p j) = x (colours i j)) : False := by
  have pos := colour_ne_zero p hp colours x edge (by decide) 1
  have sep : x 0 - x 3 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 4) ≠ 3))
  apply excludes_pattern p colours x edge terms
    (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) pos) (pow_ne_zero 2 sep))
  change _ = ((-1)) * ((x 0 + x 0 - 0) * ((x 0 + x 0 - 0) * (x 1 + x 1 - 0) - (x 0 + x 1 - x 3) * (x 1 + x 0 - x 3)) -
      (x 0 + x 0 - x 1) * ((x 0 + x 0 - x 1) * (x 1 + x 1 - 0) - (x 0 + x 1 - x 3) * (x 1 + x 0 - x 3)) +
      (x 0 + x 1 - x 3) * ((x 0 + x 0 - x 1) * (x 1 + x 0 - x 3) - (x 0 + x 0 - 0) * (x 1 + x 0 - x 3))) + (((-4)) * ((x 0 + x 0 - 0) * ((x 0 + x 1 - x 3) * (x 1 + x 2 - x 2) - (x 0 + x 2 - x 2) * (x 1 + x 1 - 0)) -
      (x 0 + x 1 - x 3) * ((x 0 + x 0 - x 1) * (x 1 + x 2 - x 2) - (x 0 + x 2 - x 2) * (x 1 + x 0 - x 3)) +
      (x 0 + x 2 - x 2) * ((x 0 + x 0 - x 1) * (x 1 + x 1 - 0) - (x 0 + x 1 - x 3) * (x 1 + x 0 - x 3))) + (0))
  ring

end Erdos132.CompactFiveSiteCertificate

#print axioms Erdos132.CompactFiveSiteCertificate.impossible
