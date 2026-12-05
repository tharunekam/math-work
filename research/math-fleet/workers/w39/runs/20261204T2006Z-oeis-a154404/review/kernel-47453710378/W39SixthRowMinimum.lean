import W39FiveRowsFinal
import W39SixthRow

namespace W39SixthRow

open OMA.S_oeis_a154404 HouZengCertificate

theorem arbitrarily_large_at_minimum (N : ℕ) :
    ∃ n > N, n % M = R ∧ (∃ p : ℕ, WitnessAt n (p,27,6)) ∧
      IsLeast {t : ℕ | ∃ p s : ℕ, WitnessAt n (p,s,t)} 6 ∧ 0 < a n := by
  obtain ⟨n, hN, hn, hw, ha⟩ := arbitrarily_large N
  refine ⟨n, hN, hn, hw, least_index_of_bound hw ?_, ha⟩
  intro p s t h
  exact W39FiveRows.registered_witness_index hn h

end W39SixthRow

#print axioms W39SixthRow.arbitrarily_large_at_minimum
