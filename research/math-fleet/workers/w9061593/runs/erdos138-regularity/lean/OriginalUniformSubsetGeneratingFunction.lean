import OriginalUniformSubsetAllHits
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

private theorem product_of_prescribed_hits {α : Type*} [DecidableEq α]
    (J U : Finset α) (u : ℝ) :
    (∏ x ∈ J, if x ∈ U then u else 0) = if J ⊆ U then u^J.card else 0 := by
  by_cases all : J ⊆ U
  · rw [if_pos all]
    calc
      _ = ∏ _x ∈ J, u := Finset.prod_congr rfl fun x hx => if_pos (all hx)
      _ = _ := by simp
  · rw [if_neg all]
    obtain ⟨x,hx,miss⟩ := Finset.not_subset.mp all
    exact Finset.prod_eq_zero hx (if_neg miss)

theorem real_uniform_subset_all_hits {α : Type*} [DecidableEq α]
    (O J : Finset α) (inside : J ⊆ O) (hn : O.Nonempty) (t : ℕ) (ht : t ≤ O.card) :
    (((O.powersetCard t).filter (J ⊆ ·)).card : ℝ) ≤
      ((O.powersetCard t).card : ℝ)*((t:ℝ)/O.card)^J.card := by
  have positive : (0:ℝ) < O.card := by exact_mod_cast Finset.card_pos.mpr hn
  rw [div_pow,← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos positive _)).2
  exact_mod_cast original_uniform_subset_all_hits O J inside t ht

/-- For any physical query set Q and uniform t-element exterior subset, its positive
generating function is dominated by independent Bernoulli variables of density t/|O|.
Both sides are multiplied by the true number of fixed-cardinality outcomes. -/
theorem original_uniform_subset_generating_function {α : Type*} [DecidableEq α]
    (O Q : Finset α) (inside : Q ⊆ O) (hn : O.Nonempty) (t : ℕ) (ht : t ≤ O.card)
    (u : ℝ) (hu : 0 ≤ u) :
    (∑ U ∈ O.powersetCard t, ∏ x ∈ Q, (1 + if x ∈ U then u else 0)) ≤
      ((O.powersetCard t).card : ℝ)*(1+((t:ℝ)/O.card)*u)^Q.card := by
  classical
  let family := O.powersetCard t
  let ρ : ℝ := (t:ℝ)/O.card
  calc
    _ = ∑ U ∈ family, ∑ J ∈ Q.powerset, if J ⊆ U then u^J.card else 0 := by
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.prod_one_add]
      simp_rw [product_of_prescribed_hits]
    _ = ∑ J ∈ Q.powerset, ((family.filter (J ⊆ ·)).card : ℝ)*u^J.card := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J _
      rw [← Finset.sum_filter]
      simp
    _ ≤ ∑ J ∈ Q.powerset, (family.card:ℝ)*(ρ*u)^J.card := by
      apply Finset.sum_le_sum
      intro J member
      have inc := real_uniform_subset_all_hits O J ((Finset.mem_powerset.mp member).trans inside) hn t ht
      calc
        _ ≤ ((family.card:ℝ)*ρ^J.card)*u^J.card :=
          mul_le_mul_of_nonneg_right inc (pow_nonneg hu _)
        _ = _ := by rw [mul_pow]; ring
    _ = _ := by
      rw [← Finset.mul_sum]
      apply congrArg ((family.card:ℝ)*·)
      simpa only [Finset.prod_const] using (Finset.prod_one_add (f := fun _ : α => ρ*u) Q).symm

end E138Regularity.GowersIndicatorTransfer
