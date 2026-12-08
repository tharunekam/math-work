import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

theorem split_original_label_blocks {J L V : Type*} [Fintype J] [Fintype L] [Fintype V]
    (f : (J → V) → (L → V) → ℂ) :
    (∑ w : J ⊕ L → V, f (fun j => w (Sum.inl j)) (fun k => w (Sum.inr k))) =
      ∑ s : J → V, ∑ t : L → V, f s t := by
  classical
  let g (z : (J → V) × (L → V)) := f z.1 z.2
  calc
    _ = ∑ z, g z := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow J L V) _ g (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type g

theorem integrate_independent_original_rows {J L V : Type*} [Fintype J] [Fintype L] [Fintype V]
    (f : J → (L → V) → ℂ) :
    (∑ w : J × L → V, ∏ j, f j (fun k => w (j,k)))=∏ j, ∑ t : L → V, f j t := by
  classical
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.curry J L V) _ _ (fun _ => rfl)

theorem split_boolean_original_marks {V : Type*} [Fintype V] (f : V → V → ℂ) :
    (∑ w : Bool → V, f (w false) (w true))=∑ a : V, ∑ b : V, f a b := by
  classical
  let g (z : V × V) := f z.1 z.2
  calc
    _ = ∑ z, g z := Fintype.sum_equiv (Equiv.boolArrowEquivProd V) _ g (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type g

/-- Each duplicated physical target uses two independently sampled
rectangles but only coincident output labels contribute to the retained mass. -/
theorem contract_actual_duplicate {V : Type*} [Fintype V] (μ f : V → ℂ) :
    (∑ w : Bool → V, μ (w false)*μ (w true)*(if w false=w true then (1:ℂ) else 0)*f (w false))=
      ∑ v : V, (μ v)^2*f v := by
  classical
  rw [split_boolean_original_marks (fun u v => μ u*μ v*(if u=v then (1:ℂ) else 0)*f u)]
  apply sum_congr rfl
  intro u _
  simp [mul_ite,ite_mul,pow_two]

/-- The two summand labels are independently sampled before enforcing their
actual vector sum. Eliminating the last label recovers exactly the original convolution. -/
theorem contract_actual_pair_sum {V : Type*} [Fintype V] [AddCommGroup V]
    (μ ν : V → ℂ) (s : V) :
    (∑ w : Bool → V, μ (w false)*ν (w true)*(if w false+w true=s then (1:ℂ) else 0))=
      ∑ v : V, μ v*ν (s-v) := by
  classical
  rw [split_boolean_original_marks (fun u v => μ u*ν v*(if u+v=s then (1:ℂ) else 0))]
  apply sum_congr rfl
  intro u _
  have rule (v : V) : u+v=s ↔ v=s-u := by rw [eq_sub_iff_add_eq,add_comm v u]
  simp_rw [rule]
  simp [mul_ite]

/-- Physical summand coordinates are independent and uniformly sampled,
including the empty family. -/
theorem mean_independent_original_summands {J Z : Type*} [Fintype J] [Fintype Z]
    (f : J → Z → ℂ) :
    (𝔼 q : J → Z, ∏ j : J, f j (q j))=∏ j : J, 𝔼 y : Z, f j y := by
  classical
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fun,Finset.prod_div_distrib]
  rw [Fintype.prod_sum]
  simp

end E138Regularity.PhysicalProbeSampling
