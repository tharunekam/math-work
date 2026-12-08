import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Cardinal thresholds for the greedy physical remainder are exactly the
nested-average density thresholds consumed by the original rectangle proof. -/
theorem original_remainder_density {X Z : Type*} [Fintype X] [Fintype Z]
    (R : Finset (X × Z)) :
    (𝔼 z : Z, 𝔼 x : X, if (x,z) ∈ R then (1:ℝ) else 0)=
      R.card/((Fintype.card X:ℝ)*Fintype.card Z) := by
  classical
  have count : (∑ z : Z, ∑ x : X, if (x,z) ∈ R then (1:ℝ) else 0)=(R.card:ℝ) := by
    rw [sum_comm]
    change (∑ x : X, ∑ z : Z, (fun t : X × Z => if t ∈ R then (1:ℝ) else 0) (x,z))=_
    calc
      _ = ∑ t : X × Z, if t ∈ R then (1:ℝ) else 0 := (Fintype.sum_prod_type (fun t : X × Z => if t ∈ R then (1:ℝ) else 0)).symm
      _ = _ := by simp
  simp only [Fintype.expect_eq_sum_div_card]
  rw [←sum_div,count,div_div]

/-- The genuine horizontal and vertical graph hypotheses continue to hold
on every remainder of original sites, without re-extending any row map. -/
theorem original_laws_on_remainder {G Z V : Type*} [AddCommMonoid G] [AddCommMonoid Z]
    [AddCommMonoid V] {m q : ℕ} {A R : Finset ((Fin m → G) × Z)} (sub : R ⊆ A)
    (F : (Fin m → G) → Z → V)
    (horizontal : ∀ z i w, IsAddFreimanHom q {t | (Function.update w i t,z) ∈ A} Set.univ
      (fun t => F (Function.update w i t) z))
    (vertical : ∀ w, IsAddFreimanHom q {z | (w,z) ∈ A} Set.univ (F w)) :
    (∀ z i w, IsAddFreimanHom q {t | (Function.update w i t,z) ∈ R} Set.univ
      (fun t => F (Function.update w i t) z)) ∧
    ∀ w, IsAddFreimanHom q {z | (w,z) ∈ R} Set.univ (F w) := by
  constructor
  · intro z i w
    exact IsAddFreimanHom.subset (fun _ hx => sub hx) (horizontal z i w) (fun _ _ => Set.mem_univ _)
  · intro w
    exact IsAddFreimanHom.subset (fun _ hx => sub hx) (vertical w) (fun _ _ => Set.mem_univ _)

end E138Regularity.PhysicalProbeSampling
