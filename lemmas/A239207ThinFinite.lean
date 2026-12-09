module
prelude

public import Init.NotationExtra
public import Init.RCases
public import A239207ThinCheck
public import A239207ThinPrimeDeclarations

public section
namespace A239207Tail.Join

theorem actual_first_sixteen (n : Nat) (lo : 1001 ≤ n) (hi : n ≤ 1016) :
    ∃ k : Nat, 0 < k ∧ k ≤ n ∧ (k * OMA.S_oeis_a239207.pt n * OMA.S_oeis_a239207.q n * OMA.S_oeis_a239207.r n - 1).Prime := by
  obtain ⟨hp, hq⟩ := A239207Tail.counts_correct n lo hi
  obtain ⟨k, hk, hkn, prime⟩ := certified_window n lo hi
  refine ⟨k, hk, hkn, ?_⟩
  rw [OMA.S_oeis_a239207.r, hp, hq]
  exact Nat.prime_def.mpr prime

theorem actual_expanded_H2_iff :
    (∀ n : Nat, 1000 < n → ∃ k : Nat, 0 < k ∧ k ≤ n ∧ (k * OMA.S_oeis_a239207.pt n * OMA.S_oeis_a239207.q n * OMA.S_oeis_a239207.r n - 1).Prime) ↔
      ∀ n : Nat, 1016 < n → ∃ k : Nat, 0 < k ∧ k ≤ n ∧ (k * OMA.S_oeis_a239207.pt n * OMA.S_oeis_a239207.q n * OMA.S_oeis_a239207.r n - 1).Prime :=
  tail_iff_of_window _ actual_first_sixteen

end A239207Tail.Join

#print axioms A239207Tail.Join.actual_first_sixteen
#print axioms A239207Tail.Join.actual_expanded_H2_iff
