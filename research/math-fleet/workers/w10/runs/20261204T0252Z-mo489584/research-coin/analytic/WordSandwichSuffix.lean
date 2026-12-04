-- Append after FiniteLaplace.lean and HistogramSuffix.lean.
namespace OMA.CoinAnalytic489584

noncomputable def denomPrefix (D : Set ℕ) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (T+1)).filter (· ∈ D)

noncomputable def orderedPrefix (D : Set ℕ) (H T : ℕ) : Finset (Fin H → ℕ) :=
  (Fintype.piFinset (fun _ : Fin H => denomPrefix D T)).filter (fun w => ∑ i, w i ≤ T)

theorem mem_denomPrefix {D : Set ℕ} {T s : ℕ} :
    s ∈ denomPrefix D T ↔ s ∈ D ∧ s ≤ T := by
  classical
  simp [denomPrefix, Nat.lt_succ_iff, and_comm]

theorem mem_orderedPrefix {D : Set ℕ} {H T : ℕ} {w : Fin H → ℕ} :
    w ∈ orderedPrefix D H T ↔ (∀ i, w i ∈ D) ∧ ∑ i, w i ≤ T := by
  classical
  constructor
  · intro hw
    obtain ⟨hp, htotal⟩ := Finset.mem_filter.mp hw
    refine ⟨fun i => (mem_denomPrefix.mp (Fintype.mem_piFinset.mp hp i)).1, htotal⟩
  · rintro ⟨hp, ht⟩
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_denomPrefix.mpr ⟨hp i, ?_⟩), ht⟩
    exact le_trans (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) ht

private theorem fixed_window_filter (D : Set ℕ) (H : ℕ) {n T : ℕ} (hn : n ≤ T) :
    ((Fintype.piFinset (fun _ : Fin H => denomPrefix D T)).filter (fun w => ∑ i, w i ≤ n)) =
      orderedPrefix D H n := by
  classical
  ext w
  rw [Finset.mem_filter, Fintype.mem_piFinset, mem_orderedPrefix]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨fun i => (mem_denomPrefix.mp (h i)).1, ht⟩
  · rintro ⟨h, ht⟩
    refine ⟨fun i => mem_denomPrefix.mpr ⟨h i, ?_⟩, ht⟩
    exact (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (ht.trans hn)

theorem weighted_orderedPrefix (D : Set ℕ) (H T : ℕ) (r : ℝ) :
    weightedPrefix r T (fun n => ((orderedPrefix D H n).card : ℝ)) =
      ∑ w ∈ orderedPrefix D H T, r ^ (∑ i, w i) := by
  classical
  let A := Fintype.piFinset (fun _ : Fin H => denomPrefix D T)
  let v (w : Fin H → ℕ) := ∑ i, w i
  have h (n : ℕ) (hn : n ≤ T) : A.filter (fun w => v w ≤ n) = orderedPrefix D H n :=
    fixed_window_filter D H hn
  have hs : (∑ n ∈ Finset.range T, ((orderedPrefix D H n).card : ℝ) * r ^ n) =
      ∑ n ∈ Finset.range T, ((A.filter (fun i => v i ≤ n)).card : ℝ) * r ^ n := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [h n (Finset.mem_range.mp hn).le]
  calc
    _ = weightedPrefix r T (fun n => ((A.filter (fun i => v i ≤ n)).card : ℝ)) := by
      simp only [weightedPrefix, hs, h T le_rfl]
    _ = ∑ w ∈ A.filter (fun i => v i ≤ T), r^(v w) := weightedPrefix_count_finset r T A v
    _ = _ := by rw [h T le_rfl]

/-- A finite Laplace transform of the single denominations is bounded by the
word transforms at total cutoffs T and H*T, with repetitions allowed. -/
theorem word_laplace_sandwich (D : Set ℕ) (H T : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    weightedPrefix r T (fun n => ((orderedPrefix D H n).card : ℝ)) ≤
      (∑ s ∈ denomPrefix D T, r ^ s) ^ H ∧
    (∑ s ∈ denomPrefix D T, r ^ s) ^ H ≤
      weightedPrefix r (H*T) (fun n => ((orderedPrefix D H n).card : ℝ)) := by
  classical
  rw [ordered_word_weight_sum, weighted_orderedPrefix, weighted_orderedPrefix]
  constructor
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro w _ _
      exact pow_nonneg hr _
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      have hi := Fintype.mem_piFinset.mp hw
      apply mem_orderedPrefix.mpr
      refine ⟨fun i => (mem_denomPrefix.mp (hi i)).1, ?_⟩
      calc
        ∑ i, w i ≤ ∑ _i : Fin H, T := Finset.sum_le_sum (fun i _ => (mem_denomPrefix.mp (hi i)).2)
        _ = H * T := by simp
    · intro w _ _
      exact pow_nonneg hr _

end OMA.CoinAnalytic489584

#print axioms OMA.CoinAnalytic489584.mem_denomPrefix
#print axioms OMA.CoinAnalytic489584.mem_orderedPrefix
#print axioms OMA.CoinAnalytic489584.weighted_orderedPrefix
#print axioms OMA.CoinAnalytic489584.word_laplace_sandwich
