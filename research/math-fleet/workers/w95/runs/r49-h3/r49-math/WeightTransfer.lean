import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos1052Phantom167772161

open Finset

/-- A finite Euler product contains its constant and all its linear terms. -/
theorem one_add_sum_le_product {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (h : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h0 : ∀ x ∈ S, 0 ≤ f x := fun x hx => h x (mem_insert_of_mem hx)
    have h₁ := ih h0
    have h₂ := h a (mem_insert_self a S)
    have h₃ := Finset.sum_nonneg h0
    rw [sum_insert ha, prod_insert ha]
    nlinarith [mul_nonneg h₂ h₃, mul_nonneg h₂ (sub_nonneg.mpr h₁)]

/-- A sum of charges below one bounds the product without a logarithm or exponential. -/
theorem product_complement_le_one {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (h : ∀ x ∈ S, 0 ≤ f x) :
    (1 - ∑ x ∈ S, f x) * (∏ x ∈ S, (1 + f x)) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have h0 : ∀ x ∈ S, 0 ≤ f x := fun x hx => h x (mem_insert_of_mem hx)
    have h₁ := ih h0
    have h₂ := h a (mem_insert_self a S)
    have h₃ := Finset.sum_nonneg h0
    have h₄ : 0 ≤ ∏ x ∈ S, (1 + f x) := by
      linarith [one_add_sum_le_product S f h0]
    rw [sum_insert ha, prod_insert ha]
    have he :
        (1 - (f a + ∑ x ∈ S, f x)) * ((1+f a) * ∏ x ∈ S, (1+f x)) =
        (1 - ∑ x ∈ S, f x) * (∏ x ∈ S, (1+f x)) -
        (f a * ((∑ x ∈ S, f x) + f a)) * (∏ x ∈ S, (1+f x)) := by ring
    rw [he]
    linarith [mul_nonneg (mul_nonneg h₂ (add_nonneg h₃ h₂)) h₄]

/-- Once the six stems are present, very little inverse-prime mass remains. -/
theorem outside_mass {ι : Type*} [DecidableEq ι] (S B : Finset ι) (f : ι → ℚ)
    (hBS : B ⊆ S) (h0 : ∀ x ∈ S, 0 ≤ f x)
    (hS : (∏ x ∈ S, (1 + f x)) ≤ 2)
    (hB : (∏ x ∈ B, (1 + f x)) = 262144 / 131347) :
    (∑ x ∈ S \ B, f x) ≤ 275 / 131072 := by
  have hout : ∀ x ∈ S \ B, 0 ≤ f x := fun x hx => h0 x (mem_sdiff.mp hx).1
  have hsum := one_add_sum_le_product (S \ B) f hout
  have he := Finset.prod_sdiff (f := fun x => 1 + f x) hBS
  rw [hB] at he
  linarith


/-- Charge each source to a distinct target. -/
theorem injective_charge {ι κ : Type*} [DecidableEq κ]
    (source : Finset ι) (target : Finset κ) (charge : ι → ℚ) (weight : κ → ℚ)
    (owner : ι → κ) (c : ℚ) (hc : 0 ≤ c)
    (hmem : ∀ x ∈ source, owner x ∈ target)
    (hinj : Set.InjOn owner (source : Set ι))
    (hb : ∀ x ∈ source, charge x ≤ c * weight (owner x))
    (hw : ∀ y ∈ target, 0 ≤ weight y) :
    (∑ x ∈ source, charge x) ≤ c * ∑ y ∈ target, weight y := by
  classical
  have hsub : source.image owner ⊆ target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact hmem x hx
  calc
    (∑ x ∈ source, charge x) ≤ ∑ x ∈ source, c * weight (owner x) := sum_le_sum hb
    _ = c * ∑ y ∈ source.image owner, weight y := by rw [sum_image hinj, mul_sum]
    _ ≤ c * ∑ y ∈ target, weight y :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun y hy _ => hw y hy)) hc

/-- The three charge categories may be bounded separately. -/
theorem three_charges {ι : Type*} [DecidableEq ι] (S : Finset ι) (h k : ι → Prop)
    [DecidablePred h] [DecidablePred k] (f : ι → ℚ) (c₁ c₂ c₃ : ℚ)
    (h₁ : (∑ x ∈ S.filter h, f x) ≤ c₁)
    (h₂ : (∑ x ∈ (S.filter (fun y => ¬ h y)).filter k, f x) ≤ c₂)
    (h₃ : (∑ x ∈ (S.filter (fun y => ¬ h y)).filter (fun y => ¬ k y), f x) ≤ c₃) :
    (∑ x ∈ S, f x) ≤ c₁ + c₂ + c₃ := by
  have e₁ := sum_filter_add_sum_filter_not S h f
  have e₂ := sum_filter_add_sum_filter_not (S.filter (fun y => ¬ h y)) k f
  linarith
end Erdos1052Phantom167772161
