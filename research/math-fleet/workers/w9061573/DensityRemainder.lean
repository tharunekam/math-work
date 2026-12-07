import FormalConjecturesForMathlib.Data.Set.Density
import Mathlib.Tactic.Abel

open Filter Topology
open scoped Classical

namespace Erdos25DensityRemainder

private theorem tendsto_remainder {u a e : ℕ → ℝ} {β δ : ℝ}
    (hu : ∀ n, u n = a n + e n) (ha : Tendsto a atTop (𝓝 β)) :
    Tendsto u atTop (𝓝 δ) ↔ Tendsto e atTop (𝓝 (δ - β)) := by
  constructor
  · intro h
    apply (h.sub ha).congr'
    exact Filter.Eventually.of_forall fun n => by
      change u n - a n = e n
      rw [hu]
      abel
  · intro h
    have hv : β + (δ - β) = δ := by abel
    rw [← hv]
    apply (ha.add h).congr'
    exact Filter.Eventually.of_forall fun n => (hu n).symm

/-- Disjoint membership splits any weighted finite prefix, including weight zero at zero. -/
theorem sum_filter_union {A E : Set ℕ} (h : Disjoint A E) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ s with k ∈ A ∪ E, w k) =
      (∑ k ∈ s with k ∈ A, w k) + ∑ k ∈ s with k ∈ E, w k := by
  classical
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ A
  · have he : k ∉ E := fun he => Set.disjoint_left.mp h hk he
    simp [hk, he]
  · simp [hk]

/-- Logarithmic density of a disjoint union is equivalent to the complementary
density once the density of the first component is known. -/
theorem hasLogDensity_union_iff {A E : Set ℕ} {β δ : ℝ} (h : Disjoint A E)
    (hA : A.HasLogDensity β) :
    (A ∪ E).HasLogDensity δ ↔ E.HasLogDensity (δ - β) := by
  classical
  unfold Set.HasLogDensity at hA ⊢
  apply tendsto_remainder (ha := hA)
  intro n
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ∈ A
  · have hn : k ∉ E := fun he => Set.disjoint_left.mp h hk he
    simp [hk, hn]
  · simp [hk]

theorem hasLogDensity_union_same_iff {A E : Set ℕ} {β : ℝ} (h : Disjoint A E)
    (hA : A.HasLogDensity β) :
    (A ∪ E).HasLogDensity β ↔ E.HasLogDensity 0 := by
  simpa only [sub_self] using (hasLogDensity_union_iff (δ := β) h hA)

theorem exists_hasLogDensity_union_iff {A E : Set ℕ} {β : ℝ} (h : Disjoint A E)
    (hA : A.HasLogDensity β) :
    (∃ δ, (A ∪ E).HasLogDensity δ) ↔ ∃ γ, E.HasLogDensity γ := by
  constructor
  · rintro ⟨δ, hd⟩
    exact ⟨δ - β, (hasLogDensity_union_iff h hA).1 hd⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨β + γ, (hasLogDensity_union_iff h hA).2 ?_⟩
    have hv : β + γ - β = γ := by abel
    rwa [hv]

/-- The same cancellation result for the project's natural density. -/
theorem hasDensity_union_iff {A E : Set ℕ} {β δ : ℝ} (h : Disjoint A E)
    (hA : A.HasDensity β) :
    (A ∪ E).HasDensity δ ↔ E.HasDensity (δ - β) := by
  unfold Set.HasDensity at hA ⊢
  apply tendsto_remainder (ha := hA)
  intro n
  have hset : (A ∪ E) ∩ Set.Iio n = (A ∩ Set.Iio n) ∪ (E ∩ Set.Iio n) := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have hd : Disjoint (A ∩ Set.Iio n) (E ∩ Set.Iio n) :=
    h.mono Set.inter_subset_left Set.inter_subset_left
  have hAfinite : (A ∩ Set.Iio n).Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  have hEfinite : (E ∩ Set.Iio n).Finite := (Set.finite_Iio n).subset Set.inter_subset_right
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hset,
    Set.ncard_union_eq hd hAfinite hEfinite, Nat.cast_add, add_div]

#print axioms Erdos25DensityRemainder.hasLogDensity_union_iff
#print axioms Erdos25DensityRemainder.hasLogDensity_union_same_iff
#print axioms Erdos25DensityRemainder.exists_hasLogDensity_union_iff
#print axioms Erdos25DensityRemainder.hasDensity_union_iff

end Erdos25DensityRemainder
