import ResidualFivePrimeLists5911

/-! The converse and explicit witness for the five-prime classification. -/

namespace ResidualEffectiveBound

private theorem odd_prime_from_trial {p : Nat} (lower : 3 ≤ p) (odd : p % 2 = 1)
    (checked : (List.range (p+1)).all
      (fun d => d == 1 || d == p || p % d != 0) = true) : oddPrimeDivisors5911 p := by
  refine ⟨lower, odd, ?_⟩
  intro d dvd
  have bound := Nat.le_of_dvd (by omega : 0 < p) dvd
  have row := List.all_eq_true.mp checked d (List.mem_range.mpr (by omega))
  simpa [Nat.mod_eq_zero_of_dvd dvd] using row

theorem five_prime_list_iff {N k₀ a : Nat} {ps : List Nat}
    (pair : (N=41 ∧ k₀=6) ∨ (N=53 ∧ k₀=6) ∨ (N=31 ∧ k₀=5) ∨ (N=7 ∧ k₀=3)) :
    (k₀ ≤ a+1 ∧ ps.length ≤ 5 ∧ (∀ p ∈ ps, oddPrimeDivisors5911 p) ∧
      ps.Pairwise (· < ·) ∧ (2^a+1)*numerator ps = 2^(a+1-k₀)*N*denominator ps) ↔
    N=7 ∧ k₀=3 ∧ a=6 ∧ ps=[3,5,13] := by
  constructor
  · rintro ⟨ha, len, primes, sorted, eqn⟩
    exact five_prime_list_classification pair ha len primes sorted eqn
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact odd_prime_from_trial (by decide) (by decide) (by decide)

end ResidualEffectiveBound
