import HarmonicRecovery
import FormalConjecturesForMathlib.Data.Set.Density

open Filter Finset
open scoped Topology

namespace Erdos25HarmonicRecovery

private theorem transfer_counts {s t : ℕ → ℕ} {d : ℝ}
    (close : ∀ n, s n ≤ t n + 1 ∧ t n ≤ s n + 1)
    (hs : Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (t n : ℝ) / n) atTop (𝓝 d) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hnat
  have hlo : Tendsto (fun n : ℕ => (s n : ℝ) / n - 1 / n) atTop (𝓝 d) := by
    simpa using hs.sub hinv
  have hhi : Tendsto (fun n : ℕ => (s n : ℝ) / n + 1 / n) atTop (𝓝 d) := by
    simpa using hs.add hinv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards with n
    have hc : (s n : ℝ) ≤ (t n : ℝ) + 1 := by exact_mod_cast (close n).1
    change (s n : ℝ) / n - 1 / n ≤ (t n : ℝ) / n
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · filter_upwards with n
    have hc : (t n : ℝ) ≤ (s n : ℝ) + 1 := by exact_mod_cast (close n).2
    change (t n : ℝ) / n ≤ (s n : ℝ) / n + 1 / n
    rw [← add_div]
    exact div_le_div_of_nonneg_right hc (by positivity)

open scoped Classical in
/-- The half-open interval used by official natural density and the positive
    ray prefix differ by at most one counted point. -/
theorem hasDensity_iff_prefix_counts (A : Set ℕ) (d : ℝ) :
    A.HasDensity d ↔ Tendsto (fun n : ℕ =>
      ((((Icc 1 n).filter (· ∈ A)).card : ℕ) : ℝ) / n) atTop (𝓝 d) := by
  classical
  let Q (n : ℕ) := (range n).filter (· ∈ A)
  let P (n : ℕ) := (Icc 1 n).filter (· ∈ A)
  have hA (n : ℕ) : (A ∩ Set.Iio n).ncard = (Q n).card := by
    have he : A ∩ Set.Iio n = (↑(Q n) : Set ℕ) := by
      ext k
      simp [Q, and_comm]
    simp [he]
  have hU (n : ℕ) : (Set.Iio n).ncard = n := by
    have he : Set.Iio n = (↑(range n) : Set ℕ) := by ext k; simp
    rw [he, Set.ncard_coe_finset, Finset.card_range]
  have hQ : A.HasDensity d ↔
      Tendsto (fun n : ℕ => ((Q n).card : ℝ) / n) atTop (𝓝 d) := by
    simp only [Set.HasDensity, Set.partialDensity, Set.inter_univ, Set.univ_inter, hA, hU]
  have compare (n : ℕ) :
      (P n).card ≤ (Q n).card + 1 ∧ (Q n).card ≤ (P n).card + 1 := by
    have h₁ : P n ⊆ insert n (Q n) := by
      intro k hk
      obtain ⟨bounds, hkA⟩ := mem_filter.mp hk
      obtain ⟨_, hkn⟩ := mem_Icc.mp bounds
      by_cases he : k = n
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), hkA⟩))
    have h₂ : Q n ⊆ insert 0 (P n) := by
      intro k hk
      obtain ⟨bounds, hkA⟩ := mem_filter.mp hk
      have hkn := mem_range.mp bounds
      by_cases he : k = 0
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hkA⟩))
    exact ⟨(card_le_card h₁).trans (card_insert_le _ _),
      (card_le_card h₂).trans (card_insert_le _ _)⟩
  rw [hQ]
  change Tendsto (fun n : ℕ => ((Q n).card : ℝ) / n) atTop (𝓝 d) ↔
    Tendsto (fun n : ℕ => ((P n).card : ℝ) / n) atTop (𝓝 d)
  exact ⟨transfer_counts (fun n => ⟨(compare n).2, (compare n).1⟩),
    transfer_counts compare⟩

/-- The actual implication between the upstream predicates. -/
theorem hasLogDensity_of_hasDensity {A : Set ℕ} {d : ℝ} (h : A.HasDensity d) :
    A.HasLogDensity d :=
  canonical_of_prefix_counts A ((hasDensity_iff_prefix_counts A d).mp h)

#print axioms hasDensity_iff_prefix_counts
#print axioms hasLogDensity_of_hasDensity

end Erdos25HarmonicRecovery
