import Minima

open OMA.S_oeis_a354457 (a b)

/-- The least elements in the original sequence definitions, with their
positivity and explicit upper bounds. The predicates are expanded here so
the checker compares the supplement with the registered factor conditions. -/
theorem A354457Attainment.source_minima (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {m : ℕ | ∃ S T : Finset ℕ, 0 ∉ S ∧ 0 ∉ T ∧ Disjoint S T ∧
      S.card = n ∧ T.card = n ∧ S.prod id = m ∧ T.prod id = m} (a n) ∧
    IsLeast {m : ℕ | ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧
      U.prod id = m ^ 2} (b n) ∧
    0 < a n ∧ 0 < b n ∧ a n ≤ (2 * n).factorial ∧ b n ≤ (2 * n).factorial :=
  A354457Attainment.attained_minima n hn

#print axioms A354457Attainment.factorial_square_witness
#print axioms W68.A354457.commonMinimum_attained
#print axioms W68.A354457.squareMinimum_attained
#print axioms A354457Attainment.source_minima
