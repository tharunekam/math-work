import UnitarySuccessorParity
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Historical conditional argument. The binary component cannot supply 53
when 53 is the only repeated odd prime. Its exponent of 53 is therefore zero,
so the hypothesis named `binary` below cannot occur. See UnitaryBinary53 for
the stronger exclusion and the resulting unconditional valuation sum. -/
namespace UnitaryOutsideSupplier
open scoped BigOperators

private theorem other_odd_summand {S : Finset ℕ} {b : ℕ} {w : ℕ → ℕ}
    (hb : b ∈ S) (whole : Even (∑ s ∈ S, w s)) (one : Odd (w b)) :
    ∃ s ∈ S.erase b, Odd (w s) := by
  classical
  by_contra none
  have evenRest : Even (∑ s ∈ S.erase b, w s) := by
    apply Finset.even_sum
    intro s hs
    rcases Nat.even_or_odd (w s) with ev | od
    · exact ev
    · exact False.elim (none ⟨s, hs, od⟩)
  have split := Finset.sum_erase_add S w hb
  obtain ⟨i, hi⟩ := whole
  obtain ⟨j, hj⟩ := one
  obtain ⟨k, hk⟩ := evenRest
  omega

private theorem fiftyThree_not_self_component (e : ℕ) : ¬ 53 ∣ 1 + 53^e := by
  cases e with
  | zero => decide
  | succ e => rw [pow_succ]; omega

theorem outside_supplier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 53)
    (five : 5 ∣ n) (binary : Odd ((1 + 2 ^ n.factorization 2).factorization 53)) :
    ∃ s ∈ n.primeFactors, s % 636 = 211 ∧ Odd ((s+1).factorization 53) ∧
      ¬ s ∣ (1 + 53 ^ n.factorization 53) / 2 := by
  classical
  let w (r : ℕ) := (1 + r ^ n.factorization r).factorization 53
  have p53 : Nat.Prime 53 := by decide
  have twoAt53 : (2 : ℕ).factorization 53 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 53 ∣ 2)
  have twoIn : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, h.2.ne'⟩
    by_contra missing
    have zero := Nat.factorization_eq_zero_of_not_dvd missing
    rw [zero, pow_zero] at binary
    change Odd ((2 : ℕ).factorization 53) at binary
    rw [twoAt53] at binary
    rcases binary with ⟨k, hk⟩
    omega
  have tally : (∑ r ∈ n.primeFactors, w r) = n.factorization 53 := by
    have cancel := congrArg (fun z : ℕ => z.factorization 53)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h)
    change (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)).factorization 53 =
      (2*n).factorization 53 at cancel
    rw [Nat.factorization_prod_apply (fun r hr => by positivity),
      Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) h.2.ne',
      Finsupp.add_apply, twoAt53, zero_add] at cancel
    exact cancel
  have ev : Even (∑ r ∈ n.primeFactors, w r) := tally ▸
    ModThreeComponents.exponent_even h unique
  obtain ⟨s, hs, odd⟩ := other_odd_summand twoIn ev binary
  obtain ⟨s2, member⟩ := Finset.mem_erase.mp hs
  have sp := Nat.prime_of_mem_primeFactors member
  have sn := Nat.dvd_of_mem_primeFactors member
  have hw : 1 ≤ w s := by obtain ⟨k, hk⟩ := odd; omega
  have divides := (p53.dvd_iff_one_le_factorization
    (by positivity : 1 + s ^ n.factorization s ≠ 0)).mpr hw
  have s53 : s ≠ 53 := by
    rintro rfl
    exact fiftyThree_not_self_component _ divides
  have single := ModThreeComponents.fac_one h.2.ne' unique member s2 s53
  have d : 53 ∣ s+1 := by simpa [single, Nat.add_comm] using divides
  have odd53 : Odd ((s+1).factorization 53) := by
    simpa [w, single, Nat.add_comm] using odd
  have nonzero : s % 3 ≠ 0 := by
    intro mod0
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) sp).mp
      (Nat.dvd_of_mod_eq_zero mod0)
    omega
  have residue : s % 3 = 1 := by
    by_contra miss
    have eq := ModThreeComponents.ordinary_eq h unique sp sn s2 s53 (by omega)
      (by decide : Nat.Prime 5) five (by decide) (by decide) (by decide)
    omega
  have parity := UnitarySuccessorParity.successor_parity h unique sp sn s2 s53 residue
  have ds2 : 2 ∣ s+1 := by
    obtain ⟨j, hj⟩ := sp.odd_of_ne_two s2
    omega
  have lo := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero s)).mp ds2
  obtain ⟨j, hj⟩ := odd53
  have ds4 : 4 ∣ s+1 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero s)).mpr
      (show 2 ≤ (s+1).factorization 2 by omega)
  refine ⟨s, member, ?_, ⟨j, hj⟩, ?_⟩
  · omega
  · intro inComponent
    have even := (UnitarySuccessorParity.factors_of_53_component h unique sp inComponent).2
    omega

#print axioms outside_supplier
end UnitaryOutsideSupplier
