import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace Fleet661

open scoped BigOperators

theorem exists_prime_one_mod_four_finset_card (k : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧ S.card = k := by
  have hinf := Nat.infinite_setOfPred_prime_and_modEq
    (q := 4) (a := 1) (by decide) (by decide)
  obtain ⟨S, hS, hk⟩ := hinf.exists_subset_card_eq k
  exact ⟨S, fun _ hp => hS hp, hk⟩

theorem exists_prime_one_mod_four_split_product_gt (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p % 4 = 1) ∧
      C < ∏ p ∈ S, (2 - 1 / (p : ℝ)) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 3 / 2 by norm_num)
  obtain ⟨S, hS, hcard⟩ := exists_prime_one_mod_four_finset_card k
  refine ⟨S, hS, hk.trans_le ?_⟩
  calc
    (3 / 2 : ℝ) ^ k = ∏ _p ∈ S, (3 / 2 : ℝ) := by simp [hcard]
    _ ≤ ∏ p ∈ S, (2 - 1 / (p : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => by norm_num)
      intro p hp
      have htwo : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.two_le
      have hpos : 0 < (p : ℝ) := by linarith
      have hfrac : 1 / (p : ℝ) ≤ 1 / 2 := (div_le_iff₀ hpos).mpr (by linarith)
      linarith

end Fleet661
