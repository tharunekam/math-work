import Mathlib

namespace OMA.CoinFiniteBudget489584

/-- A bound on all finite sums gives convergence to zero along denominations. -/
theorem tail_small_of_finite_budget (S : Set ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hbudget : ∀ T : Finset ℕ, (∀ s ∈ T, s ∈ S) → ∑ s ∈ T, w s ≤ B) :
    ∀ e : ℝ, 0 < e → ∃ a : ℕ, ∀ s ∈ S, a ≤ s → w s < e := by
  classical
  intro e he
  by_contra! hfail
  have many (k : ℕ) : ∃ T : Finset ℕ, T.card = k ∧ ∀ s ∈ T, s ∈ S ∧ e ≤ w s := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨T, hc, hall⟩ := ih
      obtain ⟨s, hs, hbound, hweight⟩ := hfail (T.sup id + 1)
      have hnot : s ∉ T := by
        intro hm
        have hle : s ≤ T.sup id := Finset.le_sup (f := id) hm
        omega
      refine ⟨insert s T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot, hc]
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact ⟨hs, hweight⟩
        · exact hall t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (B/e)
  have hbig : B < (k:ℝ)*e := (div_lt_iff₀ he).mp hk
  obtain ⟨T, hcard, hall⟩ := many k
  have hsum : (k:ℝ)*e ≤ ∑ s ∈ T, w s := by
    calc
      (k:ℝ)*e = ∑ _s ∈ T, e := by simp [hcard, nsmul_eq_mul]
      _ ≤ ∑ s ∈ T, w s := Finset.sum_le_sum (fun s hs => (hall s hs).2)
  exact (not_lt_of_ge (hsum.trans (hbudget T (fun s hs => (hall s hs).1)))) hbig

/-- Each distinct denomination in a normal multiset consumes one of its slots. -/
theorem sum_membership_le_card (T : Finset ℕ) (M : Multiset ℕ) :
    (∑ s ∈ T, if s ∈ M then (1:ℝ) else 0) ≤ (M.card:ℝ) := by
  classical
  let U := T.filter (fun s => s ∈ M)
  have hsub : U.val ≤ M := (Multiset.le_iff_subset U.nodup).2 (by
    intro s hs
    exact (Finset.mem_filter.mp (show s ∈ U from hs)).2)
  have hcard : U.card ≤ M.card := Multiset.card_le_card hsub
  calc
    (∑ s ∈ T, if s ∈ M then (1:ℝ) else 0) = ∑ _s ∈ U, (1:ℝ) := by
      simp only [U, Finset.sum_filter]
    _ = (U.card:ℝ) := by simp
    _ ≤ (M.card:ℝ) := by exact_mod_cast hcard

end OMA.CoinFiniteBudget489584

#print axioms OMA.CoinFiniteBudget489584.tail_small_of_finite_budget
#print axioms OMA.CoinFiniteBudget489584.sum_membership_le_card
