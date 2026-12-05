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

namespace A354457Attainment

/-- The square products themselves, as in Schoenfield's description of the sequence. -/
def squareProducts (n : ℕ) : Set ℕ :=
  {q | ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧ U.prod id = q ∧
    ∃ r : ℕ, q = r ^ 2}

theorem least_square_product (n : ℕ) : IsLeast (squareProducts n) (b n ^ 2) := by
  obtain ⟨U, hu, hc, hp⟩ := W68.A354457.squareMinimum_attained n
  refine ⟨⟨U, hu, hc, hp, b n, rfl⟩, ?_⟩
  intro q hq
  obtain ⟨V, hv, hd, hprod, r, rfl⟩ := hq
  have hr : b n ≤ r := (W68.A354457.squareMinimum_isLeast n).2 ⟨V, hv, hd, hprod⟩
  simpa only [pow_two] using Nat.mul_le_mul hr hr

/-- The sequence value is the natural square root of the least admissible square. -/
theorem original_sqrt_formula (n : ℕ) (hn : 2 ≤ n) :
    a n = Nat.sqrt (sInf (squareProducts n)) := by
  have least := least_square_product n
  have product_eq : sInf (squareProducts n) = b n ^ 2 :=
    le_antisymm (Nat.sInf_le least.1) (least.2 (Nat.sInf_mem ⟨_, least.1⟩))
  calc
    a n = b n := _root_.A354457.full_minima_equality n hn
    _ = Nat.sqrt (b n ^ 2) := (Nat.sqrt_eq' (b n)).symm
    _ = Nat.sqrt (sInf (squareProducts n)) := congrArg Nat.sqrt product_eq.symm

end A354457Attainment

#print axioms A354457Attainment.factorial_square_witness
#print axioms W68.A354457.commonMinimum_attained
#print axioms W68.A354457.squareMinimum_attained
#print axioms A354457Attainment.source_minima
#print axioms A354457Attainment.least_square_product
#print axioms A354457Attainment.original_sqrt_formula
