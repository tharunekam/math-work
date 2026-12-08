import PatternSoundness
import ReflectedGramCore
import Mathlib.Tactic

namespace Erdos132.Heptagon5483

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PatternSoundness (MinorIndex distanceTable realizes_table tableMinor tableMinor_zero)

abbrev word : Nat := 0x101021148a04a440

def label (i j : Fin 7) : Fin 4 :=
  ⟨Erdos132.ReflectedPattern.digit 7 word i.val j.val % 4, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- The six vanishing planar Gram minors give both signed homogeneous
relations for the three squared lengths of the registered seven-point word. -/
theorem homogeneous (p : Fin 7 → Plane) (q : Fin 4 → ℝ)
    (measured : ∀ i j : Fin 7, i < j → sqDist (p i) (p j) = q (label i j)) :
    -(q 0)^3 + 6*(q 0)^2*(q 1) - 5*(q 0)*(q 1)^2 + (q 1)^3 = 0 ∧
    q 0 * ((q 0-q 1)^2 - q 0*q 2) = 0 := by
  have vanish (s : MinorIndex (Fin 7)) : tableMinor (distanceTable label q) s = 0 :=
    tableMinor_zero p _ (realizes_table p label q measured) s
  have m0 := vanish ⟨0, ![1,2,3], ![1,2,3]⟩
  change
    ((q 0) + (q 0) - 0) * (((q 0) + (q 0) - 0) * ((q 1) + (q 1) - 0) - ((q 0) + (q 1) - (q 2)) * ((q 1) + (q 0) - (q 2))) -
    ((q 0) + (q 0) - (q 1)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 1) - 0) - ((q 0) + (q 1) - (q 2)) * ((q 1) + (q 0) - (q 0))) +
    ((q 0) + (q 1) - (q 0)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 0) - (q 2)) - ((q 0) + (q 0) - 0) * ((q 1) + (q 0) - (q 0))) = 0 at m0
  have m1 := vanish ⟨0, ![1,2,3], ![1,2,4]⟩
  change
    ((q 0) + (q 0) - 0) * (((q 0) + (q 0) - 0) * ((q 1) + (q 2) - (q 1)) - ((q 0) + (q 2) - (q 1)) * ((q 1) + (q 0) - (q 2))) -
    ((q 0) + (q 0) - (q 1)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 2) - (q 1)) - ((q 0) + (q 2) - (q 1)) * ((q 1) + (q 0) - (q 0))) +
    ((q 0) + (q 2) - (q 2)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 0) - (q 2)) - ((q 0) + (q 0) - 0) * ((q 1) + (q 0) - (q 0))) = 0 at m1
  have m2 := vanish ⟨0, ![1,2,3], ![1,2,5]⟩
  change
    ((q 0) + (q 0) - 0) * (((q 0) + (q 0) - 0) * ((q 1) + (q 2) - (q 0)) - ((q 0) + (q 2) - (q 2)) * ((q 1) + (q 0) - (q 2))) -
    ((q 0) + (q 0) - (q 1)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 2) - (q 0)) - ((q 0) + (q 2) - (q 2)) * ((q 1) + (q 0) - (q 0))) +
    ((q 0) + (q 2) - (q 1)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 0) - (q 2)) - ((q 0) + (q 0) - 0) * ((q 1) + (q 0) - (q 0))) = 0 at m2
  have m3 := vanish ⟨0, ![1,2,3], ![1,2,6]⟩
  change
    ((q 0) + (q 0) - 0) * (((q 0) + (q 0) - 0) * ((q 1) + (q 1) - (q 2)) - ((q 0) + (q 1) - (q 0)) * ((q 1) + (q 0) - (q 2))) -
    ((q 0) + (q 0) - (q 1)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 1) - (q 2)) - ((q 0) + (q 1) - (q 0)) * ((q 1) + (q 0) - (q 0))) +
    ((q 0) + (q 1) - (q 2)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 0) - (q 2)) - ((q 0) + (q 0) - 0) * ((q 1) + (q 0) - (q 0))) = 0 at m3
  have m4 := vanish ⟨0, ![1,2,3], ![1,4,5]⟩
  change
    ((q 0) + (q 0) - 0) * (((q 0) + (q 2) - (q 1)) * ((q 1) + (q 2) - (q 0)) - ((q 0) + (q 2) - (q 2)) * ((q 1) + (q 2) - (q 1))) -
    ((q 0) + (q 2) - (q 2)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 2) - (q 0)) - ((q 0) + (q 2) - (q 2)) * ((q 1) + (q 0) - (q 0))) +
    ((q 0) + (q 2) - (q 1)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 2) - (q 1)) - ((q 0) + (q 2) - (q 1)) * ((q 1) + (q 0) - (q 0))) = 0 at m4
  have m5 := vanish ⟨0, ![1,2,3], ![1,5,6]⟩
  change
    ((q 0) + (q 0) - 0) * (((q 0) + (q 2) - (q 2)) * ((q 1) + (q 1) - (q 2)) - ((q 0) + (q 1) - (q 0)) * ((q 1) + (q 2) - (q 0))) -
    ((q 0) + (q 2) - (q 1)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 1) - (q 2)) - ((q 0) + (q 1) - (q 0)) * ((q 1) + (q 0) - (q 0))) +
    ((q 0) + (q 1) - (q 2)) * (((q 0) + (q 0) - (q 1)) * ((q 1) + (q 2) - (q 0)) - ((q 0) + (q 2) - (q 2)) * ((q 1) + (q 0) - (q 0))) = 0 at m5
  constructor
  · linear_combination (3/7 : ℝ)*m0 + (3/7 : ℝ)*m1 - (6/7 : ℝ)*m2 -
      (2/7 : ℝ)*m3 - (2/7 : ℝ)*m4 - (3/14 : ℝ)*m5
  · linear_combination -(2/7 : ℝ)*m0 - (2/7 : ℝ)*m1 +
      (3/14 : ℝ)*m2 + (3/14 : ℝ)*m3

/-- One positive reference squared length fixes the actual cubic chart,
without choosing an angular embedding or a particular ordering of the three
real conjugates of the cubic. -/
theorem normalized (p : Fin 7 → Plane) (q : Fin 4 → ℝ) (positive : 0 < q 0)
    (measured : ∀ i j : Fin 7, i < j → sqDist (p i) (p j) = q (label i j)) :
    let t := q 1 / q 0
    t^3 - 5*t^2 + 6*t - 1 = 0 ∧ q 2 = q 0*(t-1)^2 := by
  dsimp only
  obtain ⟨cubic,coordinate⟩ := homogeneous p q measured
  have coord := (mul_eq_zero.mp coordinate).resolve_left positive.ne'
  constructor
  · field_simp [positive.ne']
    nlinarith only [cubic]
  · field_simp [positive.ne']
    nlinarith only [coord,coordinate]

#print axioms Erdos132.Heptagon5483.homogeneous
#print axioms Erdos132.Heptagon5483.normalized

end Erdos132.Heptagon5483
