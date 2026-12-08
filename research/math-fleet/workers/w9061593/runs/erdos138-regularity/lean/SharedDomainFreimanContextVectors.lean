import Mathlib

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical

/-- A common domain lets every genuine original fiber be synchronized
in a single vector-valued Freiman law, with no dependence on the
number of recorded contexts. -/
theorem shared_domain_vector_freiman {G K U : Type*} [AddCommMonoid G] [AddCommMonoid K]
    {m : ℕ} (A : Set G) (f : G→U→K)
    (law : ∀ u, IsAddFreimanHom m A Set.univ (fun x => f x u)) :
    IsAddFreimanHom m A Set.univ f := by
  have evalSum (s : Multiset G) (u : U) :
      (s.map f).sum u=(s.map (fun x => f x u)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp [ih]
  refine ⟨fun _ _ => Set.mem_univ _,?_⟩
  intro s t hs ht cs ct eq
  funext u
  rw [evalSum,evalSum]
  exact (law u).map_sum_eq_map_sum hs ht cs ct eq

/-- In a rectangular original domain, package all possible other-axis
settings into the output vector. All physical evaluation maps on a single
axis then use one shared order-six law. -/
theorem true_cartesian_context_row_law {I G K : Type*} [DecidableEq I]
    [AddCommMonoid G] [AddCommMonoid K] {m : ℕ} (A : I→Set G) (g : (I→G)→K)
    (law : ∀ (i : I) (u : I→G), (∀ j, u j∈A j) →
      IsAddFreimanHom m (A i) Set.univ (fun x => g (Function.update u i x))) (i : I) :
    IsAddFreimanHom m (A i) Set.univ (fun x (u : ∀ j, A j) =>
      g (Function.update (fun j => (u j).val) i x)) := by
  apply shared_domain_vector_freiman
  intro u
  exact law i _ (fun j => (u j).property)

end E138Regularity.PhysicalProbeSampling
