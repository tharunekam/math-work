import CanonicalR1
import SplitForestCancellation

/-!
Actual ambient bounds for any list of ordinary prime factors of a unitary-perfect integer.
The product balance and prime-power decomposition below are the unchanged canonical R1
proofs by @adammcarter, based on Subbarao and Warren. The forest numerator is the original
788f definition. Session sess-20261211-2242-f2f3 supplies only this general subset adapter.
-/

namespace FreeComponentF2f3

open scoped BigOperators
open Erdos1052.SplitForestDyadic
open OMA.R_Erdos1052_erdos_1052_R1

/-- The prime-power partial product reduces to the actual list product at exponent one. -/
theorem ordinary_list_ppart {n : Nat} {S : List Nat} (nd : S.Nodup)
    (ordinary : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    (∏ p ∈ S.toFinset, p ^ n.factorization p) = S.prod := by
  classical
  calc
    (∏ p ∈ S.toFinset, p ^ n.factorization p) = ∏ p ∈ S.toFinset, p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [(ordinary p (List.mem_toFinset.mp hp)).2.2, pow_one]
    _ = S.prod := by simpa only [List.map_id_fun', id_eq] using List.prod_toFinset (fun p : Nat => p) nd

/-- These factors divide the original integer, with all multiplicities justified by R1. -/
theorem ordinary_list_prod_dvd {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    {S : List Nat} (nd : S.Nodup)
    (ordinary : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    S.prod ∣ n := by
  classical
  have sub : S.toFinset ⊆ n.primeFactors := by
    intro p hp
    exact (ordinary p (List.mem_toFinset.mp hp)).1
  have part := (mem_udiv.mp (ppart_mem_udiv h.2.ne' sub)).1
  rw [ordinary_list_ppart nd ordinary] at part
  exact part

/-- A proper ordinary-prime subproduct has Euler ratio strictly below two.
The binary factor is retained in the complement and gives the strict inequality. -/
theorem ordinary_list_euler_cap {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) {S : List Nat} (nd : S.Nodup)
    (ordinary : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    eulerNum S < 2 * S.prod := by
  classical
  let Q := S.toFinset
  let T := n.primeFactors \ Q
  let f : Nat → Nat := fun p => p ^ n.factorization p
  have sub : Q ⊆ n.primeFactors := by
    intro p hp
    exact (ordinary p (List.mem_toFinset.mp hp)).1
  have two_mem : 2 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero h.2.ne').mpr ⟨Nat.prime_two, even⟩
  have two_not : 2 ∉ Q := by
    intro hp
    exact (ordinary 2 (List.mem_toFinset.mp hp)).2.1 rfl
  have nonempty : T.Nonempty := ⟨2, Finset.mem_sdiff.mpr ⟨two_mem, two_not⟩⟩
  have positive (p : Nat) (hp : p ∈ T) : 0 < f p := by
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
  have residual_lt : (∏ p ∈ T, f p) < ∏ p ∈ T, (1 + f p) := by
    apply Finset.prod_lt_prod_of_nonempty positive
    · intro p _
      omega
    · exact nonempty
  have qden : (∏ p ∈ Q, f p) = S.prod := ordinary_list_ppart nd ordinary
  have qnum : (∏ p ∈ Q, (1 + f p)) = eulerNum S := by
    calc
      (∏ p ∈ Q, (1 + f p)) = ∏ p ∈ Q, (p + 1) := by
        apply Finset.prod_congr rfl
        intro p hp
        dsimp [f]
        rw [(ordinary p (List.mem_toFinset.mp hp)).2.2, pow_one, Nat.add_comm]
      _ = eulerNum S := by
        simpa only [eulerNum, Nat.succ_eq_add_one] using
          List.prod_toFinset (fun p : Nat => p + 1) nd
  have den_split : (∏ p ∈ T, f p) * S.prod = n := by
    rw [← qden]
    exact (Finset.prod_sdiff sub).trans (prod_primeFactors_pow_self h.2.ne')
  have num_split : (∏ p ∈ T, (1 + f p)) * eulerNum S = 2 * n := by
    rw [← qnum]
    exact (Finset.prod_sdiff sub).trans (prod_eq_two_mul h)
  have euler_positive : 0 < eulerNum S := by
    apply List.prod_pos_iff_forall_pos_nat.mpr
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.succ_pos p
  have scaled : (∏ p ∈ T, f p) * eulerNum S < (∏ p ∈ T, f p) * (2 * S.prod) := by
    calc
      (∏ p ∈ T, f p) * eulerNum S < (∏ p ∈ T, (1 + f p)) * eulerNum S :=
        Nat.mul_lt_mul_of_pos_right residual_lt euler_positive
      _ = 2 * n := num_split
      _ = (∏ p ∈ T, f p) * (2 * S.prod) := by rw [← den_split]; ring
  exact Nat.lt_of_mul_lt_mul_left scaled

end FreeComponentF2f3
