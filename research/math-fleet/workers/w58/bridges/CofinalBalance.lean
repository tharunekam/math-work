import SparseEquivalence

/-! Near-optimal witnesses may contain many empty squares if opposite-only
two-edge squares compensate for them. Counts use the canonical eight flags
per geometric square. -/

open Filter Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.EmptySquare

/-- Exact unnormalised second moment about half the ambient degree. -/
theorem signed_degree_moment {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    (∑ v : Fin n → Bool, (2 * (H.degree v : ℤ) - (n : ℤ)) ^ 2) =
      (2 : ℤ)^n * n + (emptyCount H : ℤ) - (oppositeCount H : ℤ) := by
  have id := (OMA.R_Erdos86_erdos_86_R2.square_sum_identities H hH hfree).2
  change (emptyCount H : ℤ) - (oppositeCount H : ℤ) =
    (n : ℤ) * ((n : ℤ)-1) * 2^n - 8*((n : ℤ)-1)*(H.edgeSet.ncard : ℤ) +
    4 * ∑ v : Fin n → Bool, ((H.degree v * (H.degree v - 1) : ℕ) : ℤ) at id
  have hand : (∑ v : Fin n → Bool, (H.degree v : ℤ)) = 2 * (H.edgeSet.ncard : ℤ) := by
    exact_mod_cast OMA.R_Erdos86_erdos_86_R2.sum_degree_eq_twice_ncard H
  have expand (d : ℕ) : (2 * (d : ℤ) - (n : ℤ))^2 =
      4 * ((d * (d-1) : ℕ) : ℤ) + (4-4*(n : ℤ))*(d : ℤ) + (n : ℤ)^2 := by
    cases d with
    | zero => simp
    | succ d => simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ]; ring
  have order : Fintype.card (Fin n → Bool) = 2^n := by simp [Fintype.card_pi]
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, order, Nat.cast_pow, Nat.cast_ofNat, hand]
  linear_combination -id

/-- For a regular graph the signed count depends only on its degree. -/
theorem regular_square_imbalance {n r : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) (hd : ∀ v, H.degree v = r) :
    (emptyCount H : ℤ) - (oppositeCount H : ℤ) =
      (2 : ℤ)^n * ((2 * (r : ℤ) - (n : ℤ))^2 - n) := by
  have h := signed_degree_moment H hH hfree
  have order : Fintype.card (Fin n → Bool) = 2^n := by simp [Fintype.card_pi]
  simp only [hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, order,
    Nat.cast_pow, Nat.cast_ofNat] at h
  linear_combination -h

theorem imbalance_degree_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) (hfree : ¬ cycleGraph 4 ⊑ H) :
    4 * (2 : ℝ) ^ n * (meanDegree H - (n : ℝ) / 2) ^ 2 ≤
      (2 : ℝ) ^ n * n + ((emptyCount H : ℝ) - (oppositeCount H : ℝ)) := by
  have h := OMA.R_Erdos86_erdos_86_R2.empty_square_excess H hH hfree
  change 4 * (2 : ℝ) ^ n * ((meanDegree H - (n : ℝ) / 2) ^ 2 - (n : ℝ) / 4) +
    4 * (∑ v : Fin n → Bool, ((H.degree v : ℝ) - meanDegree H) ^ 2) =
    (emptyCount H : ℝ) - (oppositeCount H : ℝ) at h
  have hv : 0 ≤ ∑ v : Fin n → Bool, ((H.degree v : ℝ) - meanDegree H) ^ 2 :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  linarith only [h, hv]

theorem dense_forces_imbalance :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ hypercube n →
      (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      (¬ cycleGraph 4 ⊑ H) →
      2 * ε ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ (emptyCount H : ℝ) - (oppositeCount H : ℝ) := by
  intro ε hε
  have heps : 0 < 2 * ε ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ε ^ 2))
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
  intro H hH he hf
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : (1 : ℝ) < (n : ℝ) * (2 * ε ^ 2) :=
    (div_lt_iff₀ heps).mp (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  have hn1 : n - 1 + 1 = n := by omega
  have hpow : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
    conv_lhs => rw [← hn1]
    rw [pow_succ]
  have hdegree : (1 / 2 + ε) * (n : ℝ) ≤ meanDegree H := by
    unfold meanDegree
    apply (le_div_iff₀ (by positivity)).mpr
    rw [hpow]
    linarith only [he]
  have hdiff : ε * n ≤ meanDegree H - (n : ℝ) / 2 := by linarith
  have hsq := mul_self_le_mul_self (show 0 ≤ ε * (n : ℝ) by positivity) hdiff
  have hsize := mul_lt_mul_of_pos_right hd hp
  have hl : 2 * ε ^ 2 * (n : ℝ) ^ 2 + n ≤ 4 * (meanDegree H - (n : ℝ) / 2) ^ 2 := by
    nlinarith only [hsize, hsq]
  have hscaled := mul_le_mul_of_nonneg_right hl (show 0 ≤ (2 : ℝ) ^ n by positivity)
  have hb := imbalance_degree_bound H hH hf
  linarith only [hscaled, hb]

def BalancedNearWitness (η : ℝ) (n : ℕ) : Prop :=
  ∃ M : SimpleGraph (Fin n → Bool),
    M ≤ hypercube n ∧ (¬ cycleGraph 4 ⊑ M) ∧
    (emptyCount M : ℝ) - (oppositeCount M : ℝ) < 2 * η ^ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ∧
    ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n → (¬ cycleGraph 4 ⊑ H) →
      (H.edgeSet.ncard : ℝ) ≤ (M.edgeSet.ncard : ℝ) + η * n * 2 ^ (n - 1 : ℕ)

def CofinalBalancedWitnesses : Prop :=
  ∀ η : ℝ, 0 < η → ∃ᶠ n : ℕ in atTop, BalancedNearWitness η n

theorem root_of_cofinal_balanced_witnesses (witnesses : CofinalBalancedWitnesses) :
    type_of% @Erdos86.erdos_86 := by
  apply MathFleet.W58.CofinalDimensions.root_of_one_dimension
  intro δ hδ
  have hη : 0 < δ / 2 := by positivity
  obtain ⟨b, hb⟩ := eventually_atTop.mp (dense_forces_imbalance (δ / 2) hη)
  obtain ⟨m, hm, hnear⟩ := frequently_atTop.mp (witnesses (δ / 2) hη) (max b 1)
  have hmb : b ≤ m := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  refine ⟨m, hm1, ?_⟩
  intro H hH hf
  obtain ⟨M, hM, hfree, hsparse, hdom⟩ := hnear
  have hlow : (M.edgeSet.ncard : ℝ) < (1 / 2 + δ / 2) * m * 2 ^ (m - 1 : ℕ) :=
    lt_of_not_ge (fun hsize => (not_lt_of_ge (hb m hmb M hM hsize hfree)) hsparse)
  have hdist := hdom H hH hf
  have hm' : m - 1 + 1 = m := by omega
  have hpow : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [← hm']
    rw [pow_succ]
  rw [hpow]
  linarith only [hlow, hdist]

theorem root_iff_cofinal_balanced_witnesses :
    (type_of% @Erdos86.erdos_86) ↔ CofinalBalancedWitnesses := by
  refine ⟨?_, root_of_cofinal_balanced_witnesses⟩
  intro root η hη
  apply ((sparse_near_maximizers_of_root root η hη).frequently).mono
  intro n hs
  obtain ⟨M, hM, hf, he, hdom⟩ := hs
  refine ⟨M, hM, hf, ?_, hdom⟩
  have ho : (0 : ℝ) ≤ (oppositeCount M : ℝ) := by positivity
  linarith only [he, ho]

end MathFleet.W58.EmptySquare

#print axioms MathFleet.W58.EmptySquare.imbalance_degree_bound
#print axioms MathFleet.W58.EmptySquare.dense_forces_imbalance
#print axioms MathFleet.W58.EmptySquare.root_iff_cofinal_balanced_witnesses

#print axioms MathFleet.W58.EmptySquare.signed_degree_moment
#print axioms MathFleet.W58.EmptySquare.regular_square_imbalance
