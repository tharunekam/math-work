import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

/-- Centering on all equally likely outcomes bounds the conditional mean on a selected
part by twice the original fraction discarded. Denominators are cleared, so an empty
part also satisfies the assertion. -/
theorem centered_restriction_numerator {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (v : Ω → ℝ) (bounded : ∀ i, |v i| ≤ 1) (centered : ∑ i, v i = 0) :
    (Fintype.card Ω : ℝ) * |∑ i ∈ S, v i| ≤ 2 * (S.card : ℝ) * Sᶜ.card := by
  have bound (U : Finset Ω) : |∑ i ∈ U, v i| ≤ (U.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ U, |v i| := Finset.abs_sum_le_sum_abs v U
      _ ≤ ∑ _i ∈ U, (1 : ℝ) := Finset.sum_le_sum fun i _ => bounded i
      _ = _ := by simp
  have split := Finset.sum_add_sum_compl S v
  rw [centered] at split
  have opposite : (∑ i ∈ S, v i) = -(∑ i ∈ Sᶜ, v i) := by linarith only [split]
  have other : |∑ i ∈ S, v i| ≤ ((Sᶜ).card : ℝ) := by
    rw [opposite, abs_neg]
    exact bound Sᶜ
  have total : (S.card : ℝ) + Sᶜ.card = Fintype.card Ω := by
    exact_mod_cast Finset.card_add_card_compl S
  rw [← total]
  have a := mul_le_mul_of_nonneg_left other (by positivity : 0 ≤ (S.card : ℝ))
  have b := mul_le_mul_of_nonneg_left (bound S) (by positivity : 0 ≤ ((Sᶜ).card : ℝ))
  nlinarith only [a,b]

noncomputable def distinctLabelDraws (K X : Type*) [Fintype K] [Fintype X] [DecidableEq K] :
    Finset (K → X) := by
  classical
  exact Finset.univ.filter Function.Injective

/-- The actual centered mixed moment of a sample without replacement from any fixed bounded
population. The right hand side counts only repetitions among independent labels. -/
theorem without_replacement_product_numerator {K X : Type*} [Fintype K] [Nonempty K]
    [DecidableEq K] [Fintype X] [DecidableEq X] (v : X → ℝ)
    (bounded : ∀ i, |v i| ≤ 1) (centered : ∑ i, v i = 0) :
    (Fintype.card (K → X) : ℝ) *
        |∑ f ∈ distinctLabelDraws K X, ∏ i, v (f i)| ≤
      2 * ((distinctLabelDraws K X).card : ℝ) * (distinctLabelDraws K X)ᶜ.card := by
  classical
  have zero : (∑ f : K → X, ∏ i, v (f i)) = 0 := calc
    _ = ∏ _i : K, ∑ x : X, v x := (Fintype.prod_sum (fun (_i : K) (x : X) => v x)).symm
    _ = _ := by simp [centered]
  have boundedProduct (f : K → X) (S : Finset K) : |∏ i ∈ S, v (f i)| ≤ 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi, abs_mul]
      simpa using mul_le_mul (bounded (f i)) ih (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  exact centered_restriction_numerator (distinctLabelDraws K X) (fun f => ∏ i, v (f i))
    (fun f => boundedProduct f Finset.univ) zero

end E138Regularity.GowersIndicatorTransfer
