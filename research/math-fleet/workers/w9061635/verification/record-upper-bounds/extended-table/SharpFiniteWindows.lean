import FiniteWindows
import ExpandedHigherWitnesses
import ExactLevelsInWindows

namespace WilsonExpandedWindows
open Finset OMA.S_oeis_a059958

/-- The current explicit consecutive-product witnesses for levels 24 through 34. -/
def upper (i : Fin 11) : ℕ :=
  ![11633946302454493380, 63802619805897502530, 1891859025782808017649,
    52947359934592422422045, 497808175970941461312609,
    6764261324039879014442009, 58230191320850426443427939,
    1918481460488968448250429329, 10554943949396025018696859470,
    1546016031123787394331698024564, 5242673645371019522913412196109] i

theorem upper_family (i : Fin 11) :
    a (i.val + 24) ≤ upper i ∧ base (i.val + 24) ≤ upper i + 1 := by
  fin_cases i
  · exact WilsonNewTable.upper_exact_24.2
  · exact WilsonNewTable.upper_exact_25.2
  · exact WilsonNewTable.upper_exact_26.2
  · exact WilsonNewTable.upper_exact_27.2
  · exact WilsonRefinedWitnesses.upper_exact_28.2
  · exact WilsonRefinedWitnesses.upper_exact_29.2
  · exact WilsonExpandedWitnesses.improved_upper_exact_30.2
  · exact WilsonExpandedWitnesses.sharper_upper_exact_31.2
  · exact WilsonNewTable.upper_exact_32.2
  · exact WilsonExpandedWitnesses.improved_upper_exact_33.2
  · exact WilsonExpandedWitnesses.sharper_upper_exact_34.2

/-- Every index beyond an explicit upper witness has the exact earlier
prime-product witness required by the registered high-record statement. -/
theorem earlier_after_upper (i : Fin 11) {m : ℕ} (larger : upper i < m) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = i.val + 24 ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1) := by
  obtain ⟨positive, many⟩ := Record23.least_spec (i.val + 24)
  change i.val + 24 ≤ (a (i.val + 24) * (a (i.val + 24) + 1)).primeFactors.card at many
  obtain ⟨S, subset, card⟩ := Finset.exists_subset_card_eq many
  exact ⟨a (i.val + 24), positive, (upper_family i).1.trans_lt larger,
    S, card, fun p member => (Nat.mem_primeFactors.mp (subset member)).1,
    (Finset.prod_dvd_prod_of_subset S _ id subset).trans
      (a (i.val + 24) * (a (i.val + 24) + 1)).prod_primeFactors_dvd⟩

/-- A first overshoot in these eleven levels belongs to the reduced interval. -/
theorem finite_window_necessary (i : Fin 11) (m : ℕ) (positive : 1 ≤ m)
    (overshoot : i.val + 25 ≤ (m * (m + 1)).primeFactors.card)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = i.val + 24 ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1)) :
    let lower : Fin 11 → ℕ :=
      ![1800000000000000000, 18000000000000000000, 180000000000000000000,
        1601991297602767695658, 16725280171580233835800,
        177792166982737481308293, 2003615966030675297856330,
        22932432907404912775664091, 268417245403886075431841150,
        3164592651606078362870770337, 38628776202971785578467849921]
    lower i < m ∧ m ≤ upper i := by
  constructor
  · exact (WilsonNewTable.finite_window_necessary i m positive overshoot first).1
  · by_contra! larger
    exact first (earlier_after_upper i larger)

theorem count_through_upper_28 {m : ℕ} (positive : 1 ≤ m)
    (bounded : m ≤ 497808175970941461312609) :
    (m * (m + 1)).primeFactors.card < 31 :=
  WilsonCRT.no_count_before_prime_prefix (t := 127)
    (by decide +kernel) (by decide +kernel) positive bounded

theorem count_through_upper_34 {m : ℕ} (positive : 1 ≤ m)
    (bounded : m ≤ 5242673645371019522913412196109) :
    (m * (m + 1)).primeFactors.card < 37 :=
  WilsonCRT.no_count_before_prime_prefix (t := 157)
    (by decide +kernel) (by decide +kernel) positive bounded

theorem exact_in_28_to_30 :
    ∃ k : ℕ, 28 ≤ k ∧ k ≤ 30 ∧ a k = a 28 ∧ a k = base k - 1 := by
  obtain ⟨lower, same, exactness⟩ := WilsonShortJumps.exact_at_attained_count 28
  have bound := count_through_upper_28 (Record23.least_spec 28).1
    WilsonRefinedWitnesses.upper_exact_28.2.1
  exact ⟨_, lower, by omega, same, exactness⟩

theorem exact_in_34_to_36 :
    ∃ k : ℕ, 34 ≤ k ∧ k ≤ 36 ∧ a k = a 34 ∧ a k = base k - 1 := by
  obtain ⟨lower, same, exactness⟩ := WilsonShortJumps.exact_at_attained_count 34
  have bound := count_through_upper_34 (Record23.least_spec 34).1
    WilsonExpandedWitnesses.sharper_upper_exact_34.2.1
  exact ⟨_, lower, by omega, same, exactness⟩

#print axioms upper_family
#print axioms earlier_after_upper
#print axioms finite_window_necessary
#print axioms count_through_upper_28
#print axioms count_through_upper_34
#print axioms exact_in_28_to_30
#print axioms exact_in_34_to_36
end WilsonExpandedWindows
