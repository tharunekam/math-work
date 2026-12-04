module

public import FormalConjectures.ErdosProblems.«120»
public import OctaveCriterion

/-! The fixed-octave reduction in the statement and namespace of the original
catalog. Both implications are proved without invoking the pending conjecture. -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal

namespace Erdos120.OctaveGluing

/-- The entire catalog goal is equivalent to one finite-interval construction
for bounded infinite patterns, with fixed unit period and fixed slope octave. -/
theorem catalog_iff_bounded_octave_construction :
    (∀ A : Set ℝ, A.Infinite → Erdos120For A) ↔
    ∀ A : Set ℝ, A.Infinite → Bornology.IsBounded A →
      ∀ η : ℝ≥0, 0 < η → ∃ D : Finset (ℚ × ℚ),
        volume (Icc 0 1 ∩ periodization (rationalHoles D)) < η ∧
        ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ x ∈ A, s*x+b ∈ periodization (rationalHoles D) := by
  constructor
  · intro h A hi hb
    exact (bounded_avoidance_iff_finite_rational_octave_blockers hb).mp (h A hi)
  · intro h A hi
    by_cases hb : Bornology.IsBounded A
    · exact (bounded_avoidance_iff_finite_rational_octave_blockers hb).mpr (h A hi hb)
    · exact ⟨Icc 0 1, measurableSet_Icc, by simp [Real.volume_Icc], unbounded_avoids_unit hb⟩

end Erdos120.OctaveGluing

#print axioms Erdos120.OctaveGluing.catalog_iff_bounded_octave_construction
