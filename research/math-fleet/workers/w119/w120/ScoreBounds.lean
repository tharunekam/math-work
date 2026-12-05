import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Basic

namespace OMA.A093811Packed
open Finset

theorem score_small {n : ℕ} (hn : n < 100000) :
    (∑ d ∈ n.divisors, (Nat.digits 10 d).prod) < 2^39 := by
  have hc : n.divisors.card ≤ 100000 := by
    apply (card_le_card (t := range 100000) ?_).trans_eq (card_range 100000)
    exact fun d hd => mem_range.mpr ((Nat.divisor_le hd).trans_lt hn)
  have hlen : (Nat.digits 10 99999).length = 5 := by decide +kernel
  calc
    _ ≤ n.divisors.card • (9^5) := by
      apply Finset.sum_le_card_nsmul
      intro d hd
      have hd99 : d ≤ 99999 := (Nat.divisor_le hd).trans (by omega)
      calc
        _ ≤ 9^(Nat.digits 10 d).length := List.prod_le_pow_card _ _ fun i hi =>
          Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hi)
        _ ≤ 9^5 := Nat.pow_le_pow_right (by decide)
          ((Nat.le_length_digits_le 10 d 99999 hd99).trans_eq hlen)
    _ ≤ 100000 * 9^5 := by simpa only [nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right (9^5) hc
    _ < 2^39 := by decide

end OMA.A093811Packed

namespace OMA.A093811Packed
open Finset
open scoped Pointwise

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem score_99998 :
    (∑ d ∈ Nat.divisors 99998, (Nat.digits 10 d).prod) = 78735 := by
  have h₂ : Nat.Prime 2 := by decide
  have hp : Nat.Prime 49999 := by
    have hsmall : ∀ k : Fin 224, 2 ≤ k.val → ¬ k.val ∣ 49999 := by decide +kernel
    have hs : Nat.sqrt 49999 = 223 := by decide +kernel
    refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
    intro k hk hmax
    exact hsmall ⟨k, by omega⟩ hk
  have hdiv : Nat.divisors 99998 = ({1, 2} : Finset ℕ) * {1, 49999} := by
    rw [show (99998 : ℕ) = ([2, 49999] : List ℕ).prod by decide,
      List.nat_divisors_prod]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      h₂.divisors, hp.divisors]
  rw [hdiv]
  decide +kernel

end OMA.A093811Packed
