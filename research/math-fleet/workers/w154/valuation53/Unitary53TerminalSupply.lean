import Unitary53TerminalLedger

/-! Apply the canonical H4.R1 binary witness (13,1613) to the terminal
accounting. The witness and the collision with the prime 5 are prior work
in canonical Git blob d4d484f850bae90c8f1949b38ccec57ce7ac4281. -/
namespace Unitary53TerminalSupply

open scoped BigOperators
open Unitary53TerminalPaths (ordinary terminals potential weight)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf single_dvd pair_dvd fac_one odd_dvd seed_dvd five_dvd)

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
  (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include h unique in
/-- The canonical witness 1613 excludes 13 from the binary exponent
when it is two modulo four. -/
theorem thirteen_free (res : padicValNat 2 n % 4 = 2) : ¬13 ∣ padicValNat 2 n := by
  intro multiple
  have h2 : 2 ∈ n.primeFactors := mem_pf h.2.ne' Nat.prime_two
    ((Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr
      (by rw [Nat.factorization_def _ Nat.prime_two]; omega))
  have bin := single_dvd h h2
  rw [Nat.factorization_def _ Nat.prime_two] at bin
  have five : 5 ∣ n := odd_dvd (by decide) ((five_dvd res).trans bin)
  have seed := (by decide +kernel : 1613 ∣ 2^(2*13)+1).trans
    (seed_dvd res (by decide : 13%2 = 1) multiple)
  have witness : 1613 ∣ n := odd_dvd (by decide) (seed.trans bin)
  have p5 := mem_pf h.2.ne' (by norm_num : Nat.Prime 5) five
  have p1613 := mem_pf h.2.ne' (by norm_num : Nat.Prime 1613) witness
  have joined := pair_dvd h p5 p1613 (by decide)
  rw [fac_one h.2.ne' unique p5 (by decide) (by decide),
      fac_one h.2.ne' unique p1613 (by decide) (by decide)] at joined
  have sq : (3 : ℕ)^2 ∣ n := odd_dvd (by decide)
    ((by decide : (3 : ℕ)^2 ∣ (1+5^1)*(1+1613^1)).trans joined)
  exact (by decide : (3 : ℕ) ≠ 53) ((unique 3).mp ⟨by decide, by decide, sq⟩)

include h unique in
/-- For every unitary perfect n with unique repeated odd prime 53, the
binary component is coprime to 53. -/
theorem binary_clear : ¬53 ∣ 2^(padicValNat 2 n)+1 := by
  intro dv
  have rem := (SeedForestAllocation.first_seed_53_iff _).mp dv
  apply thirteen_free h unique (by omega)
  exact ⟨4*(padicValNat 2 n/52)+2, by omega⟩

include h unique in
/-- The ordinary successors have to supply every copy of 53, for all
binary exponents. -/
theorem terminal_supply (K : ℕ) (bounded : ∀ p ∈ ordinary n, potential p ≤ K) :
    n.factorization 53 ≤ ∑ p ∈ terminals n, (K-potential p+weight p) := by
  have balance := Unitary53TerminalLedger.exact_balance h unique
  rw [Nat.factorization_eq_zero_of_not_dvd (binary_clear h unique), zero_add] at balance
  rw [balance]
  exact Unitary53TerminalPaths.terminal_bound h unique K bounded

end Unitary53TerminalSupply
