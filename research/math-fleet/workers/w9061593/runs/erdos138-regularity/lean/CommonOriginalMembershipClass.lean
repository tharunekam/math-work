import Mathlib.Combinatorics.Pigeonhole

open Finset
namespace E138Regularity.PhysicalProbeSampling

/-- On at least a 2⁻ᵐ fraction of arbitrary original marked sites, all
m labels have identical domain membership. Coordinates of labels that
occur can then be evaluated simultaneously on the selected domain. -/
theorem common_original_membership_class {X : Type*} (m : ℕ) (S : Finset X)
    (domains : Fin m → Set X) :
    ∃ B : Finset (Fin m), ∃ T : Finset X, T ⊆ S ∧
      (S.card:ℝ)/(2:ℝ)^m≤T.card ∧ ∀ x ∈ T, ∀ j, j ∈ B ↔ x ∈ domains j := by
  classical
  let mask := fun x : X => univ.filter (fun j : Fin m => x ∈ domains j)
  have count : ((univ : Finset (Finset (Fin m))).card:ℝ)=2^m := by simp
  have total : (univ : Finset (Finset (Fin m))).card • ((S.card:ℝ)/(2:ℝ)^m)≤(S.card:ℝ) := by
    rw [nsmul_eq_mul,count]
    have nz : (2:ℝ)^m≠0 := by positivity
    exact le_of_eq (by field_simp [nz])
  obtain ⟨B,_,pop⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s:=S) (t:=(univ : Finset (Finset (Fin m)))) (f:=mask)
    (fun _ _ => mem_univ _) univ_nonempty total
  refine ⟨B,S.filter (fun x => mask x=B),filter_subset _ _,pop,?_⟩
  intro x hx j
  rw [←(mem_filter.mp hx).2]
  simp only [mask,mem_filter,mem_univ,true_and]

end E138Regularity.PhysicalProbeSampling
