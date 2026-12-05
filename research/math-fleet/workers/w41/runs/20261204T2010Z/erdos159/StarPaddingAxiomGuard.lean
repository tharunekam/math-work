import C4StarPadding

/-! Signature and axiom checks for C4StarPadding. -/

open SimpleGraph
open scoped Classical

example (n m : ℕ) (G : SimpleGraph (Fin m)) (hn : 1 ≤ n)
    (hC4 : ¬ (cycleGraph 4).IsContained G) (htri : G.CliqueFree 3)
    (hcomp : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    ∃ M : ℕ, m ≤ M ∧ ∃ H : SimpleGraph (Fin M),
      ¬ (cycleGraph 4).IsContained H ∧ H.CliqueFree 3 ∧
      ¬ (completeGraph (Fin (2*n+1))).IsContained Hᶜ ∧
      ∃ x : Fin M, 2*n+1 < 2*(Finset.univ.filter (H.Adj x)).card :=
  Erdos159StarPadding.exists_high_degree_padding n m G hn hC4 htri hcomp

#print axioms Erdos159StarPadding.exists_high_degree_padding
