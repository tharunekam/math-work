import Mathlib

open Filter Asymptotics
open scoped Topology

/-- The independently specified obstruction from positive normalized mass in a moving interval. -/
def W28Expected.{u} : Prop :=
  ∀ {I : Type u} {L : Filter I} [NeBot L] {F : ℝ → ℝ} {point slope lower : ℝ}
    {left right scale : I → ℝ},
    0 < lower →
    Tendsto scale L (𝓝 0) →
    (fun i => left i - point) =O[L] scale →
    (fun i => right i - point) =O[L] scale →
    (fun i => right i - left i) =o[L] scale →
    (∀ᶠ i in L, lower ≤ (F (right i) - F (left i)) / scale i) →
    ¬ HasDerivAt F slope point
