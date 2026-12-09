import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Extremal Euler-product estimates for a finite set of distinct primes
with excluded residues. -/

namespace ResidualEulerExtremum6070

/-- A set of at most as many elements as F has no larger product if
all its extra factors are below a threshold and all missing factors of F
are above that threshold. -/
theorem extremal_product (T F : Finset ℕ) (f : ℕ → ℚ) (z : ℚ) (hz : 1 ≤ z)
    (nonneg : ∀ p, 0 ≤ f p) (size : T.card ≤ F.card)
    (upper : ∀ p ∈ T, p ∉ F → f p ≤ z) (lower : ∀ p ∈ F, z ≤ f p) :
    (∏ p ∈ T, f p) ≤ ∏ p ∈ F, f p := by
  let I := T ∩ F
  have iT : I ⊆ T := Finset.inter_subset_left
  have iF : I ⊆ F := Finset.inter_subset_right
  have count : (T \ I).card ≤ (F \ I).card := by
    rw [Finset.card_sdiff_of_subset iT, Finset.card_sdiff_of_subset iF]
    omega
  have product : (∏ p ∈ T \ I, f p) ≤ ∏ p ∈ F \ I, f p := by
    calc
      _ ≤ ∏ _p ∈ T \ I, z := by
        apply Finset.prod_le_prod (fun p _ => nonneg p)
        intro p hp
        obtain ⟨mem,notI⟩ := Finset.mem_sdiff.mp hp
        exact upper p mem (fun h => notI (Finset.mem_inter.mpr ⟨mem,h⟩))
      _ = z^(T \ I).card := by simp
      _ ≤ z^(F \ I).card := pow_le_pow_right₀ hz count
      _ = ∏ _p ∈ F \ I, z := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => le_trans (by decide : (0:ℚ)≤1) hz)
        fun p hp => lower p ((Finset.mem_sdiff.mp hp).1)
  rw [← Finset.prod_sdiff iT, ← Finset.prod_sdiff iF]
  exact mul_le_mul_of_nonneg_right product (Finset.prod_nonneg (fun p _ => nonneg p))

def factor (p : ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)

def smallPrimes : Finset ℕ := {7,13,31,37,43,61,67,73,79,97,103,109,127,139,151}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem small_prime_list :
    ∀ p : Fin 152, p.val.Prime → p.val ≠ 3 → p.val ≠ 19 →
      p.val % 3 ≠ 2 → p.val ∈ smallPrimes := by decide

/-- At most fifteen eligible primes have Euler ratio strictly below 149/100. -/
theorem fifteen_prime_ratio (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime)
    (res : ∀ p ∈ T, p ≠ 3 ∧ p ≠ 19 ∧ p%3 ≠ 2) (size : T.card ≤ 15) :
    (∏ p ∈ T, factor p) < 149/100 := by
  have exactCard : smallPrimes.card = 15 := by decide
  have all : ∀ p ∈ smallPrimes, 0 < p ∧ p ≤ 151 := by decide
  have bound := extremal_product T smallPrimes factor (152/151) (by norm_num)
    (fun p => by unfold factor; positivity) (by omega) (by
      intro p hp missing
      obtain ⟨p3,p19,pm⟩ := res p hp
      have high : 151 < p := by
        by_contra! lo
        exact missing (small_prime_list ⟨p,by omega⟩ (pr p hp) p3 p19 pm)
      unfold factor
      have pos : (0:ℚ)<p := by exact_mod_cast (pr p hp).pos
      rw [div_le_div_iff₀ pos (by norm_num)]
      have high' : (151:ℚ) ≤ p := by exact_mod_cast (show 151 ≤ p by omega)
      linarith) (by
      intro p hp
      obtain ⟨pp,small⟩ := all p hp
      have pos : (0:ℚ)<p := by exact_mod_cast pp
      have small' : (p:ℚ) ≤ 151 := by exact_mod_cast small
      unfold factor
      rw [div_le_div_iff₀ (by norm_num) pos]
      linarith)
  apply lt_of_le_of_lt bound
  norm_num [smallPrimes, factor, Finset.prod_insert]

end ResidualEulerExtremum6070
