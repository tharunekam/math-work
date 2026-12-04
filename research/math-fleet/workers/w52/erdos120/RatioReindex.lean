module

public import Mathlib.Topology.Instances.Real.Lemmas

public section

open Filter Topology

namespace Erdos120

/-- Reindexing an antitone positive sequence cannot eliminate every arbitrarily
large downward relative jump, even if the reindexing repeats earlier terms. -/
theorem arbitrarily_small_ratio_after_reindex {a : ℕ → ℝ}
    (hanti : Antitone a) (hpos : ∀ n, 0 < a n)
    (hgap : ∀ c > (0 : ℝ), ∀ M : ℕ, ∃ n ≥ M, a (n + 1) / a n < c)
    (g : ℕ → ℕ) (hcofinal : ∀ M K : ℕ, ∃ k ≥ K, M < g k)
    (c : ℝ) (hc : 0 < c) (K : ℕ) :
    ∃ k ≥ K, a (g (k + 1)) / a (g k) < c := by
  obtain ⟨n, hn, hfall⟩ := hgap c hc (g K)
  have hfall' := (div_lt_iff₀ (hpos n)).mp hfall
  by_contra! h
  have trapped (d : ℕ) : g (K + d) ≤ n := by
    induction d with
    | zero => simpa using hn
    | succ d ih =>
      by_contra! hcross
      have hhi : a (g (K + d + 1)) ≤ a (n + 1) :=
        hanti (by simpa only [Nat.add_assoc] using (Nat.succ_le_of_lt hcross))
      have hlo : a n ≤ a (g (K + d)) := hanti ih
      have hstep := (le_div_iff₀ (hpos (g (K + d)))).mp (h (K + d) (by omega))
      exact (not_lt_of_ge hstep)
        (hhi.trans_lt (hfall'.trans_le (mul_le_mul_of_nonneg_left hlo hc.le)))
  obtain ⟨k, hk, hkn⟩ := hcofinal n K
  have := trapped (k - K)
  have hsum : K + (k - K) = k := by omega
  rw [hsum] at this
  omega

/-- For a sequence whose consecutive ratios tend to zero, Jiang–Xi's
eventual lower ratio bound fails for every cofinal reordering of its terms. -/
theorem no_eventual_ratio_lower_bound_after_reindex {a : ℕ → ℝ}
    (hanti : Antitone a) (hpos : ∀ n, 0 < a n)
    (hzero : Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 0))
    (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    ¬ ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c ≤ a (g (k + 1)) / a (g k) := by
  rintro ⟨c, hc, hevent⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hevent
  have gaps (e : ℝ) (he : 0 < e) (M : ℕ) :
      ∃ n ≥ M, a (n + 1) / a n < e := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hzero.eventually_lt_const he)
    exact ⟨max N M, le_max_right _ _, hN _ (le_max_left _ _)⟩
  have cofinal (M K' : ℕ) : ∃ k ≥ K', M < g k := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually_ge_atTop (M + 1))
    exact ⟨max N K', le_max_right _ _, hN _ (le_max_left _ _)⟩
  obtain ⟨k, hk, hsmall⟩ :=
    arbitrarily_small_ratio_after_reindex hanti hpos gaps g cofinal c hc K
  exact (not_lt_of_ge (hK k hk)) hsmall

#print axioms arbitrarily_small_ratio_after_reindex
#print axioms no_eventual_ratio_lower_bound_after_reindex

end Erdos120
