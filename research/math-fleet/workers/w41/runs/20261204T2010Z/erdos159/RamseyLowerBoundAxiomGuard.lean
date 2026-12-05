import C4RamseyLowerBound

/-! Signature and axiom checks for C4RamseyLowerBound. -/

open SimpleGraph Finset Erdos159DegreeNormalization
open scoped Classical

example (n : ℕ) (G : SimpleGraph (Fin (3*n + n.choose 2 + 1))) :
    (cycleGraph 4).IsContained G ∨ (completeGraph (Fin n)).IsContained Gᶜ :=
  c4_ramsey_witness n G

example {m n : ℕ} (G : SimpleGraph (Fin m))
    (h4 : ¬ (cycleGraph 4).IsContained G)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    m < graphRamsey (cycleGraph 4) (completeGraph (Fin n)) :=
  bad_order_lt_graphRamsey G h4 hi

example (h : ∃ (c : ℝ) (_ : 0 < c) (C : ℝ),
    ∀ n : ℕ, 1 ≤ n →
      (graphRamsey (cycleGraph 4) (completeGraph (Fin n)) : ℝ) ≤ C*(n : ℝ)^(2-c)) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (m : ℝ) ≤ A*(n : ℝ)^(2-ε) :=
  uniform_of_erdos159 h

#print axioms Erdos159DegreeNormalization.c4_ramsey_witness
#print axioms Erdos159DegreeNormalization.bad_order_lt_graphRamsey
#print axioms Erdos159DegreeNormalization.uniform_of_erdos159
