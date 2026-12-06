import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Small parameter spaces have thin images under Lipschitz maps on countably many
pieces. The dimensions are real dimensions, and pieces can be arbitrary subsets. -/

namespace W863LipschitzImages

open Set
open scoped ENNReal NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]

/-- A countable union of images of subsets of E under maps that are locally
Lipschitz on those subsets has Hausdorff dimension at most the dimension of E. -/
theorem dimH_le_of_cover {ι : Type*} [Countable ι] (pieces : ι → Set E)
    (f : ι → E → F) {s : Set F} (cover : s ⊆ ⋃ i, f i '' pieces i)
    (localLip : ∀ i, ∀ x ∈ pieces i, ∃ C : ℝ≥0,
      ∃ t ∈ 𝓝[pieces i] x, LipschitzOnWith C (f i) t) :
    dimH s ≤ (Module.finrank ℝ E : ℝ≥0∞) := by
  calc
    dimH s ≤ dimH (⋃ i, f i '' pieces i) := dimH_mono cover
    _ = ⨆ i, dimH (f i '' pieces i) := dimH_iUnion _
    _ ≤ (Module.finrank ℝ E : ℝ≥0∞) := by
      refine iSup_le fun i => ?_
      calc
        dimH (f i '' pieces i) ≤ dimH (pieces i) :=
          dimH_image_le_of_locally_lipschitzOn (localLip i)
        _ ≤ dimH (univ : Set E) := dimH_mono (subset_univ _)
        _ = (Module.finrank ℝ E : ℝ≥0∞) := Real.dimH_univ_eq_finrank E

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A strict ambient dimension gap forces empty interior. -/
theorem interior_empty_of_cover {ι : Type*} [Countable ι] (pieces : ι → Set E)
    (f : ι → E → F) {s : Set F} (cover : s ⊆ ⋃ i, f i '' pieces i)
    (localLip : ∀ i, ∀ x ∈ pieces i, ∃ C : ℝ≥0,
      ∃ t ∈ 𝓝[pieces i] x, LipschitzOnWith C (f i) t)
    (gap : Module.finrank ℝ E < Module.finrank ℝ F) : interior s = ∅ := by
  by_contra h
  have bound := dimH_le_of_cover pieces f cover localLip
  rw [Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr h)] at bound
  exact (not_le_of_gt gap) (by exact_mod_cast bound)

/-- The finite-coordinate form used for real scalar multiples of projector
columns. Each piece needs only its own Lipschitz bound. -/
theorem coordinates {d m : ℕ} {ι : Type*} [Countable ι]
    (pieces : ι → Set (Fin d → ℝ)) (f : ι → (Fin d → ℝ) → (Fin m → ℝ))
    {s : Set (Fin m → ℝ)} (cover : s ⊆ ⋃ i, f i '' pieces i)
    (lip : ∀ i, ∃ C : ℝ≥0, LipschitzOnWith C (f i) (pieces i))
    (gap : d < m) : interior s = ∅ := by
  apply interior_empty_of_cover pieces f cover
  · intro i x _
    obtain ⟨C, hC⟩ := lip i
    exact ⟨C, pieces i, self_mem_nhdsWithin, hC⟩
  · simpa only [Module.finrank_fin_fun] using gap

end W863LipschitzImages
