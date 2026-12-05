import C4DegreeNormalization

/-! Signature and axiom checks for C4DegreeNormalization. -/

open scoped Classical
open Finset SimpleGraph Erdos159DegreeNormalization

example : H1 = (∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ v : Fin m, 2 * (Finset.univ.filter (G.Adj v)).card ≤ n) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)) := rfl

example : H2 = (∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∃ v : Fin m, n < 2 * (Finset.univ.filter (G.Adj v)).card) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)) := rfl

example : UniformBound = (∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)) := rfl

example {m n : ℕ} (G : SimpleGraph (Fin m))
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) {S : Finset (Fin m)}
    (hS : Gᶜ.IsClique (S : Set (Fin m))) : S.card < n :=
  compl_clique_card_lt G hi hS

example {m n k : ℕ} (G : SimpleGraph (Fin m)) (hnk : n ≤ k)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    ¬ (completeGraph (Fin k)).IsContained Gᶜ :=
  no_indep_mono G hnk hi

example {m n : ℕ} (G : SimpleGraph (Fin m)) (htri : G.CliqueFree 3)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) (v : Fin m) :
    (Finset.univ.filter (G.Adj v)).card < n :=
  degree_lt_of_triangle_free G htri hi v

example {ε A : ℝ}
    (h : ∀ (k M : ℕ) (H : SimpleGraph (Fin M)), 1 ≤ k →
      ¬ (cycleGraph 4).IsContained H → H.CliqueFree 3 →
      ¬ (completeGraph (Fin k)).IsContained Hᶜ →
      (∀ v : Fin M, 2 * (Finset.univ.filter (H.Adj v)).card ≤ k) →
      (M : ℝ) ≤ A * (k : ℝ) ^ (2 - ε))
    {n m : ℕ} (G : SimpleGraph (Fin m)) (hn : 1 ≤ n)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h3 : G.CliqueFree 3)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    (m : ℝ) ≤ (A * (2 : ℝ) ^ (2 - ε)) * (n : ℝ) ^ (2 - ε) :=
  doubled_order_bound h G hn h4 h3 hi

example (hlow : ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ v : Fin m, 2 * (Finset.univ.filter (G.Adj v)).card ≤ n) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε) :=
  uniform_of_low_degree hlow

example (hlow : ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ v : Fin m, 2 * (Finset.univ.filter (G.Adj v)).card ≤ n) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∃ v : Fin m, n < 2 * (Finset.univ.filter (G.Adj v)).card) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε) :=
  high_degree_of_low_degree hlow

#print axioms compl_clique_card_lt
#print axioms no_indep_mono
#print axioms degree_lt_of_triangle_free
#print axioms doubled_order_bound
#print axioms uniform_of_low_degree
#print axioms high_degree_of_low_degree
