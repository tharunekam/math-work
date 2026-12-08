import AllOrientedPhysicalModels

namespace OMA.OriginalMultiaffine
open Finset
open scoped BigOperators

/-- Compose every input axis of a physical multiaffine polynomial with
its affine coordinate map. One coefficient table works for all points
and all choices of which coordinates happen to be zero. -/
theorem affine_model_coordinates {K I : Type*} [CommRing K] [Fintype I]
    (c : Finset I → K) (a b : I → K) :
    ∃ C : Finset I → K, ∀ x : I → K,
      evaluate C x=evaluate c (fun i => a i+b i*x i) := by
  classical
  let C (T : Finset I) := ∑ S : Finset I,
    if T ⊆ S then c S*(∏ i ∈ T, b i)*(∏ i ∈ S \ T, a i) else 0
  refine ⟨C, ?_⟩
  intro x
  unfold evaluate
  simp only [C, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have turn : (∏ i ∈ S, (a i+b i*x i)) = ∏ i ∈ S, (b i*x i+a i) :=
    Finset.prod_congr rfl (fun i _ => add_comm _ _)
  have masks : S.powerset = univ.filter (fun T : Finset I => T ⊆ S) := by
    ext T
    simp
  rw [turn,Finset.prod_add,Finset.mul_sum,masks,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases sub : T ⊆ S
  · simp only [if_pos sub,Finset.prod_mul_distrib]
    ring
  · simp [sub]

/-- A polynomial in the ordinary local indices is a polynomial on the
original prime-field coordinates once all physical steps are nonzero.
The change of variables costs neither a new list entry nor a new mark. -/
theorem index_model_on_physical_coordinates {K I : Type*} [Field K] [Fintype I]
    (c : Finset I → K) (a q : I → K) (nz : ∀ i, q i ≠ 0) :
    ∃ C : Finset I → K, ∀ j : I → K,
      evaluate C (fun i => a i+q i*j i)=evaluate c j := by
  obtain ⟨C, model⟩ := affine_model_coordinates c (fun i => -(a i)/(q i)) (fun i => 1/(q i))
  refine ⟨C, ?_⟩
  intro j
  rw [model]
  apply congrArg (evaluate c)
  funext i
  field_simp [nz i]
  ring

end OMA.OriginalMultiaffine
