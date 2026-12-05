import C4HighDegreeNormalization

/-! Signature and axiom checks for C4HighDegreeNormalization. -/

open Finset SimpleGraph Erdos159DegreeNormalization
open scoped Classical

example {ε A : ℝ} (hA : 1 ≤ A)
    (hhigh : ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∃ v : Fin m, n < 2 * (Finset.univ.filter (G.Adj v)).card) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε))
    {n m : ℕ} (G : SimpleGraph (Fin m)) (hn : 1 ≤ n)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h3 : G.CliqueFree 3)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    (m : ℝ) ≤ (A * max 1 ((3 : ℝ) ^ (2 - ε))) * (n : ℝ) ^ (2 - ε) :=
  padded_order_bound hA hhigh G hn h4 h3 hi

example (h : ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∃ v : Fin m, n < 2 * (Finset.univ.filter (G.Adj v)).card) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε)) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε) :=
  uniform_of_high_degree h

example : H2 → H1 := low_degree_of_high_degree
example : H1 ↔ H2 := low_degree_iff_high_degree

#print axioms padded_order_bound
#print axioms uniform_of_high_degree
#print axioms low_degree_of_high_degree
#print axioms low_degree_iff_high_degree
