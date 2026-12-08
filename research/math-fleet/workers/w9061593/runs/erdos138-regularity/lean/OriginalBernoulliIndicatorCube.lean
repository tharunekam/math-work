import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open Finset

namespace E138Regularity.GowersIndicatorTransfer

def measuredSign (b : Bool) : ℝ := if b then 1 else -1

def siteWeight (f : ℝ) (b : Bool) : ℝ := (1 + measuredSign b * f) / 2

theorem site_weight_nonnegative {f : ℝ} (hf : |f| ≤ 1) (b : Bool) :
    0 ≤ siteWeight f b := by
  obtain ⟨low,high⟩ := abs_le.mp hf
  cases b <;> simp [siteWeight, measuredSign] <;> linarith

theorem site_weight_total (f : ℝ) : ∑ b : Bool, siteWeight f b = 1 := by
  rw [Fintype.sum_bool]
  simp only [siteWeight, measuredSign, if_true, if_false, one_mul, neg_one_mul]
  ring

theorem site_weight_mean (f : ℝ) : ∑ b : Bool, siteWeight f b * measuredSign b = f := by
  rw [Fintype.sum_bool]
  simp [siteWeight, measuredSign]
  <;> ring

private theorem product_on_actual_sites {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (f : X → ℝ) :
    (∏ x : X, if x ∈ S then f x else 1) = ∏ x ∈ S, f x := by
  rw [← Finset.prod_filter]
  simp

/-- A finite nonnegative probability distribution on all actual Boolean
sets with the desired independent site means. -/
theorem original_indicator_weight_total {X : Type*} [Fintype X] [DecidableEq X] (F : X → ℝ) :
    (∑ z : X → Bool, ∏ x, siteWeight (F x) (z x)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [site_weight_total]

/-- The exact moment on any finite set of distinct genuine sites. -/
theorem original_indicator_joint_moment {X : Type*} [Fintype X] [DecidableEq X] (F : X → ℝ) (S : Finset X) :
    (∑ z : X → Bool, (∏ x, siteWeight (F x) (z x)) *
        ∏ x ∈ S, measuredSign (z x)) = ∏ x ∈ S, F x := by
  classical
  let localWeight (x : X) (b : Bool) :=
    siteWeight (F x) b * (if x ∈ S then measuredSign b else 1)
  calc
    _ = ∑ z : X → Bool, ∏ x, localWeight x (z x) := by
      apply sum_congr rfl
      intro z _
      simp only [localWeight, Finset.prod_mul_distrib, product_on_actual_sites]
    _ = ∏ x, ∑ b : Bool, localWeight x b := (Fintype.prod_sum localWeight).symm
    _ = ∏ x : X, if x ∈ S then F x else 1 := by
      apply prod_congr rfl
      intro x _
      by_cases hx : x ∈ S
      · simp [localWeight, hx, site_weight_mean]
      · simp [localWeight, hx, site_weight_total]
    _ = _ := product_on_actual_sites _ _

/-- In particular the product on a physical cube with no repeated
corner has expectation exactly the corresponding bounded-function product. -/
theorem original_indicator_injective_corner_moment {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K]
    (F : X → ℝ) (v : K → X) (injective : Function.Injective v) :
    (∑ z : X → Bool, (∏ x, siteWeight (F x) (z x)) *
        ∏ j, measuredSign (z (v j))) = ∏ j, F (v j) := by
  classical
  have genuine (f : X → ℝ) : (∏ x ∈ univ.image v, f x) = ∏ j, f (v j) := by
    apply Finset.prod_image
    exact injective.injOn
  simpa only [genuine] using original_indicator_joint_moment F (univ.image v)

end E138Regularity.GowersIndicatorTransfer
