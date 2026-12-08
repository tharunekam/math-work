import Binary26Supplier
import Unitary53OddPaths

/-! If 53 is the only repeated odd prime, it receives no contribution from
the binary component. Its entire exponent is supplied by ordinary successors. -/
namespace UnitaryBinary53
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf single_dvd)

private def pathVertices : List ℕ := [3, 269, 1613]

theorem no_binary_supply {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 53) :
    ¬ 53 ∣ 1 + 2 ^ n.factorization 2 := by
  intro hit
  have n2 : 2 ∣ n := by
    by_contra missing
    rw [Nat.factorization_eq_zero_of_not_dvd missing, pow_zero] at hit
    exact (by decide : ¬ 53 ∣ 1 + 1) hit
  have source := single_dvd h (mem_pf h.2.ne' Nat.prime_two n2)
  have s1613 := (by decide : Nat.Coprime 1613 2).dvd_of_dvd_mul_left
    ((Binary26Supplier.forced_pair hit).2.trans source)
  have good : ∀ r ∈ pathVertices, r.Prime ∧ r ≠ 2 ∧ ¬ r^2 ∣ n := by
    intro r hr
    have pieces : r.Prime ∧ r ≠ 2 ∧ r ≠ 53 := by
      simp only [pathVertices, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num
    exact ⟨pieces.1, pieces.2.1, fun sqr => pieces.2.2 ((unique r).mp
      ⟨pieces.1, pieces.2.1, sqr⟩)⟩
  exact UnitaryOrdinaryPaths.square h good (q := 1613) (p := 269) (r := 3)
    [269] (by decide) (by decide) s1613 (by decide +kernel) (by decide)

private theorem self_zero (e : ℕ) : (1+53^e).factorization 53 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  cases e with
  | zero => decide
  | succ e => rw [pow_succ]; omega

private theorem erase_zero (S : Finset ℕ) (u : ℕ) (f : ℕ → ℕ) (zero : f u = 0) :
    (∑ r ∈ S.erase u, f r) = ∑ r ∈ S, f r := by
  by_cases hu : u ∈ S
  · simpa only [zero, Nat.add_zero] using Finset.sum_erase_add S f hu
  · rw [Finset.erase_eq_of_notMem hu]

/-- Only ordinary successors contribute to the exponent on 53. -/
theorem exact_return_sum {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 53) :
    n.factorization 53 =
      ∑ q ∈ (n.primeFactors.erase 2).erase 53, (q+1).factorization 53 := by
  let w (q : ℕ) := (1 + q ^ n.factorization q).factorization 53
  have zeroTwo : w 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (no_binary_supply h unique)
  have zeroSelf : w 53 = 0 := self_zero _
  have twoAt53 : (2 : ℕ).factorization 53 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 53 ∣ 2)
  have total := congrArg (fun z : ℕ => z.factorization 53)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h)
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization 53 =
    (2*n).factorization 53 at total
  rw [Nat.factorization_prod_apply (fun q hq => by positivity),
    Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) h.2.ne',
    Finsupp.add_apply, twoAt53, zero_add] at total
  calc
    n.factorization 53 = ∑ q ∈ n.primeFactors, w q := total.symm
    _ = ∑ q ∈ n.primeFactors.erase 2, w q := (erase_zero _ 2 w zeroTwo).symm
    _ = ∑ q ∈ (n.primeFactors.erase 2).erase 53, w q := (erase_zero _ 53 w zeroSelf).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q member
      obtain ⟨q53, tail⟩ := Finset.mem_erase.mp member
      obtain ⟨q2, qn⟩ := Finset.mem_erase.mp tail
      have qp := Nat.prime_of_mem_primeFactors qn
      have lo := (qp.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors qn)
      have hi : ¬ 2 ≤ n.factorization q := by
        intro strong
        exact q53 ((unique q).mp ⟨qp, q2, (qp.pow_dvd_iff_le_factorization h.2.ne').mpr strong⟩)
      have eq1 : n.factorization q = 1 := by omega
      simp [w, eq1, Nat.add_comm]

/-- An ordinary supplier of 53 must be at least 211. -/
theorem ordinary_return {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 53) :
    ∃ q ∈ (n.primeFactors.erase 2).erase 53, 211 ≤ q ∧ 53 ∣ q+1 := by
  classical
  let S := (n.primeFactors.erase 2).erase 53
  have matter : ∃ q ∈ S, 53 ∣ q+1 := by
    by_contra none
    have zero : (∑ q ∈ S, (q+1).factorization 53) = 0 := by
      apply Finset.sum_eq_zero
      intro q member
      exact Nat.factorization_eq_zero_of_not_dvd (fun d => none ⟨q, member, d⟩)
    have total := exact_return_sum h unique
    have atLeast := ((by decide : Nat.Prime 53).pow_dvd_iff_le_factorization h.2.ne').mp
      ((unique 53).mpr rfl).2.2
    change (∑ q ∈ (n.primeFactors.erase 2).erase 53, (q+1).factorization 53) = 0 at zero
    omega
  obtain ⟨q, member, divisor⟩ := matter
  obtain ⟨_, tail⟩ := Finset.mem_erase.mp member
  obtain ⟨q2, mem⟩ := Finset.mem_erase.mp tail
  have qp := Nat.prime_of_mem_primeFactors mem
  obtain ⟨j, form⟩ := qp.odd_of_ne_two q2
  refine ⟨q, member, ?_, divisor⟩
  by_contra! small
  have eq : q = 105 := by omega
  exact (by decide : ¬ Nat.Prime 105) (eq ▸ qp)

#print axioms no_binary_supply
#print axioms exact_return_sum
#print axioms ordinary_return
end UnitaryBinary53
