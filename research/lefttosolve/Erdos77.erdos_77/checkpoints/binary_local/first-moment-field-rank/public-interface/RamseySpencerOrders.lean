module
public import RamseySpencerExactCriterion

public section

namespace Erdos77Spencer

open Erdos77RamseyEntropy

/-- Spencer's actual real-valued sufficient condition at an arbitrary
candidate order, without restricting n to k times a power of two. -/
def admissible (k n : ℕ) : Prop :=
  Real.exp 1*(2*((k.choose 2*(n.choose (k-2)) : ℕ):ℝ)+2) ≤ (2:ℝ)^(k.choose 2)

theorem admissible_down {k m n : ℕ} (hmn : m≤n) (hn : admissible k n) : admissible k m := by
  have c := Nat.mul_le_mul_left (k.choose 2) (Nat.choose_le_choose (k-2) hmn)
  have c' : ((k.choose 2*(m.choose (k-2)) : ℕ):ℝ)≤((k.choose 2*(n.choose (k-2)) : ℕ):ℝ) := by
    exact_mod_cast c
  unfold admissible at hn ⊢
  exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le).trans hn

/-- Every integer order certified by Spencer lies below the first failing
dyadic target. When the index is positive, the preceding target is feasible. -/
theorem all_orders_bracket (k : ℕ) (hk : 2≤k) :
    (0<spencerFirstBad k → admissible k (k*2^(spencerFirstBad k-1))) ∧
    (∀ n : ℕ, admissible k n → n<k*2^(spencerFirstBad k)) := by
  constructor
  · intro h
    exact (exact_spencer_criterion k (spencerFirstBad k-1) hk).mpr (by omega)
  · intro n hn
    by_contra high
    have at_threshold := admissible_down (show k*2^(spencerFirstBad k)≤n by omega) hn
    exact (Nat.lt_irrefl (spencerFirstBad k)) ((exact_spencer_criterion k (spencerFirstBad k) hk).mp at_threshold)

/-- At every k≥248, the optimal order of the unrestricted local-lemma
certificate is between explicit successive dyadic candidate orders. -/
theorem large_order_bracket (k : ℕ) (large : 248≤k) :
    admissible k (k*2^(k/2-1)) ∧
    (∀ n : ℕ,admissible k n → n<k*2^(k/2)) := by
  have ⟨yes,no⟩ := all_orders_bracket k (by omega)
  rw [spencer_first_bad_large k large] at yes no
  exact ⟨yes (by omega),no⟩


/-- Finite maximization over all initially feasible orders is attained. -/
theorem exists_optimal_order (k : ℕ) (large : 248≤k) :
    ∃ n : ℕ, admissible k n ∧ ∀ m, admissible k m → m≤n := by
  classical
  obtain ⟨witness,ceiling⟩ := large_order_bracket k large
  let S := (Finset.range (k*2^(k/2))).filter (admissible k)
  have member {m : ℕ} (h : admissible k m) : m∈S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ceiling m h),h⟩
  have nonempty : S.Nonempty := ⟨_,member witness⟩
  refine ⟨S.max' nonempty,(Finset.mem_filter.mp (Finset.max'_mem S nonempty)).2,?_⟩
  intro m hm
  exact Finset.le_max' S m (member hm)

end Erdos77Spencer

#print axioms Erdos77Spencer.admissible_down
#print axioms Erdos77Spencer.all_orders_bracket
#print axioms Erdos77Spencer.large_order_bracket

#print axioms Erdos77Spencer.exists_optimal_order
