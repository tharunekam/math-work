import OMAStatements.S_arxiv_2602_07563

/-!
# The minimum cost and its uniform averaging bound

Averaging all cyclic shifts of a fixed row and column injection counts each
entry exactly once per matching index. The upper bound applies to arbitrary
real cost arrays. Nonnegativity is needed only for the lower bound.
-/

namespace Wastlund.CostBounds

open OMA.S_arxiv_2602_07563
open scoped BigOperators

private abbrev Matching (k m n : ℕ) :=
  (Fin k ↪ Fin m) × (Fin k ↪ Fin n)

private theorem minCost_eq_iInf {k m n : ℕ} (a : Costs m n) :
    minCost k a = ⨅ p : Matching k m n, ∑ i, a (p.1 i) (p.2 i) := by
  unfold minCost iInf
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨row, col, h⟩
    exact ⟨(row, col), h.symm⟩
  · rintro ⟨⟨row, col⟩, h⟩
    exact ⟨row, col, h.symm⟩

theorem continuous_minCost {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) :
    Continuous (minCost (m := m) (n := n) k) := by
  classical
  let : Nonempty (Matching k m n) := ⟨(Fin.castLEEmb hkm, Fin.castLEEmb hkn)⟩
  simp_rw [show minCost (m := m) (n := n) k = fun a =>
      ⨅ p : Matching k m n, ∑ i, a (p.1 i) (p.2 i) from
    funext minCost_eq_iInf, ← Finset.inf'_univ_eq_ciInf]
  apply Continuous.finset_inf'_apply
  intro p _
  fun_prop

theorem minCost_nonneg {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (a : Costs m n) (ha : ∀ i j, 0 ≤ a i j) : 0 ≤ minCost k a := by
  classical
  let : Nonempty (Matching k m n) := ⟨(Fin.castLEEmb hkm, Fin.castLEEmb hkn)⟩
  rw [minCost_eq_iInf]
  exact le_ciInf fun p => Finset.sum_nonneg fun i _ => ha (p.1 i) (p.2 i)

theorem minCost_le_matching {k m n : ℕ} (a : Costs m n)
    (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n) :
    minCost k a ≤ ∑ i, a (row i) (col i) := by
  rw [minCost_eq_iInf]
  exact ciInf_le (Set.finite_range _).bddBelow (row, col)

@[simp] theorem minCost_zero {m n : ℕ} (a : Costs m n) : minCost 0 a = 0 := by
  let : Nonempty (Matching 0 m n) :=
    ⟨(Fin.castLEEmb (Nat.zero_le m), Fin.castLEEmb (Nat.zero_le n))⟩
  simp [minCost_eq_iInf]

private theorem sum_translates {k m n : ℕ} [NeZero m] [NeZero n]
    (row : Fin k → Fin m) (col : Fin k → Fin n) (a : Costs m n) :
    (∑ r : Fin m, ∑ s : Fin n, ∑ i : Fin k, a (row i + r) (col i + s)) =
      (k : ℝ) * ∑ r, ∑ s, a r s := by
  classical
  calc
    _ = ∑ r, ∑ i, ∑ s, a (row i + r) (col i + s) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ r, ∑ s, a (row i + r) (col i + s) := Finset.sum_comm
    _ = ∑ _i : Fin k, ∑ r, ∑ s, a r s := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ r, ∑ s, a (row i + r) s := by
          apply Finset.sum_congr rfl
          intro r _
          exact Equiv.sum_comp (Equiv.addLeft (col i)) (a (row i + r))
        _ = ∑ r, ∑ s, a r s :=
          Equiv.sum_comp (Equiv.addLeft (row i)) (fun r => ∑ s, a r s)
    _ = _ := by simp [nsmul_eq_mul]

theorem minCost_le_average {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (a : Costs m n) :
    minCost k a ≤ (k : ℝ) / ((m : ℝ) * n) * ∑ r, ∑ s, a r s := by
  classical
  by_cases hk : k = 0
  · subst k
    simp
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  let row := Fin.castLEEmb hkm
  let col := Fin.castLEEmb hkn
  have shift_le (r : Fin m) (s : Fin n) :
      minCost k a ≤ ∑ i, a (row i + r) (col i + s) :=
    minCost_le_matching a (row.trans (Equiv.addRight r).toEmbedding)
      (col.trans (Equiv.addRight s).toEmbedding)
  have hsum :
      (∑ _r : Fin m, ∑ _s : Fin n, minCost k a) ≤
        ∑ r : Fin m, ∑ s : Fin n, ∑ i : Fin k, a (row i + r) (col i + s) :=
    Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => shift_le r s
  rw [sum_translates] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hsum]

theorem minCost_bounds {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (a : Costs m n) (ha : ∀ i j, 0 ≤ a i j) :
    0 ≤ minCost k a ∧
      minCost k a ≤ (k : ℝ) / ((m : ℝ) * n) * ∑ r, ∑ s, a r s :=
  ⟨minCost_nonneg hkm hkn a ha, minCost_le_average hkm hkn a⟩

end Wastlund.CostBounds
