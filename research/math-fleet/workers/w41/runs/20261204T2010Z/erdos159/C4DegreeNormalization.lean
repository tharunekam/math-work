import FormalConjectures.ErdosProblems.«159»

/-! Doubling the forbidden independent-set size removes the maximum-degree
hypothesis from the low-degree branch of the Erdős 159 triangle-free reduction. -/

namespace Erdos159DegreeNormalization

open scoped Classical
open Finset SimpleGraph

/-- The low-degree premise in the canonical R2 reduction. -/
def H1 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ v : Fin m, 2 * (Finset.univ.filter (G.Adj v)).card ≤ n) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

/-- The high-degree premise in the canonical R2 reduction. -/
def H2 : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∃ v : Fin m, n < 2 * (Finset.univ.filter (G.Adj v)).card) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

/-- The triangle-free power bound with no degree condition. -/
def UniformBound : Prop :=
  ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)

theorem compl_clique_card_lt {m n : ℕ} (G : SimpleGraph (Fin m))
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) {S : Finset (Fin m)}
    (hS : Gᶜ.IsClique (S : Set (Fin m))) : S.card < n := by
  classical
  by_contra! hge
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hge
  apply hi
  apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
  intro hfree
  exact hfree T ⟨hS.subset hTS, hT⟩

theorem no_indep_mono {m n k : ℕ} (G : SimpleGraph (Fin m)) (hnk : n ≤ k)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    ¬ (completeGraph (Fin k)).IsContained Gᶜ := by
  intro hcontain
  apply (((Gᶜ).not_cliqueFree_iff_top_isContained k).mpr hcontain)
  intro T hT
  have hlt := compl_clique_card_lt G hi hT.isClique
  have hcard := hT.card_eq
  omega

theorem degree_lt_of_triangle_free {m n : ℕ} (G : SimpleGraph (Fin m))
    (htri : G.CliqueFree 3) (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ)
    (v : Fin m) : (Finset.univ.filter (G.Adj v)).card < n := by
  classical
  apply compl_clique_card_lt G hi
  rw [isClique_compl]
  intro y hy z hz _ hyz
  have hvy : G.Adj v y :=
    (Finset.mem_filter.mp (show y ∈ Finset.univ.filter (G.Adj v) from hy)).2
  have hvz : G.Adj v z :=
    (Finset.mem_filter.mp (show z ∈ Finset.univ.filter (G.Adj v) from hz)).2
  exact htri {v, y, z} (is3Clique_triple_iff.mpr ⟨hvy, hvz, hyz⟩)

theorem doubled_order_bound {ε A : ℝ}
    (hlow : ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ v : Fin m, 2 * (Finset.univ.filter (G.Adj v)).card ≤ n) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε))
    {n m : ℕ} (G : SimpleGraph (Fin m)) (hn : 1 ≤ n)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h3 : G.CliqueFree 3)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    (m : ℝ) ≤ (A * (2 : ℝ) ^ (2 - ε)) * (n : ℝ) ^ (2 - ε) := by
  have hi' := no_indep_mono G (by omega : n ≤ 2 * n) hi
  have hdeg (v : Fin m) : 2 * (Finset.univ.filter (G.Adj v)).card ≤ 2 * n := by
    have hlt := degree_lt_of_triangle_free G h3 hi v
    omega
  have hb := hlow (2 * n) m G (by omega) h4 h3 hi' hdeg
  rw [show ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) by simp,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n)] at hb
  simpa only [mul_assoc] using hb

theorem uniform_of_low_degree (h : H1) : UniformBound := by
  obtain ⟨ε, A, hε, _, hlow⟩ := h
  refine ⟨ε, max 1 (A * (2 : ℝ) ^ (2 - ε)), hε, le_max_left _ _, ?_⟩
  intro n m G hn h4 h3 hi
  exact (doubled_order_bound hlow G hn h4 h3 hi).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

theorem high_degree_of_low_degree (h : H1) : H2 := by
  obtain ⟨ε, A, hε, hA, hb⟩ := uniform_of_low_degree h
  exact ⟨ε, A, hε, hA, fun n m G hn h4 h3 hi _ => hb n m G hn h4 h3 hi⟩

end Erdos159DegreeNormalization
