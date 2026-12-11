import UniformReservoirHitting

namespace OrdinalRay

open Set SimpleGraph Filter Cardinal
open scoped Cardinal

/-- Requests may share a filter. The number of distinct filters controls the
exceptional vertices, independently of how many dense requests are made. -/
theorem independent_hitting_grouped_uniform_targets {V I J : Type} (ma : MartinAxiomFor J)
    {κ : Cardinal} (reg : κ.IsRegular) (width : #I < κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (U : I → Ultrafilter V)
    (uniform : ∀ i, (U i : Filter V) ≤ cocardinal V reg) (row : J → I)
    (T : J → Set V) (large : ∀ j, T j ∈ U (row j)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ j, (S ∩ T j).Nonempty := by
  classical
  let B (i : I) := {x : V | G.neighborSet x ∈ U i}
  have free (i : I) : (U i : Filter V) ≤ cofinite := by
    apply (uniform i).trans
    intro T hT
    simpa using (mem_cofinite.mp hT).compl_mem_cocardinal (hreg := reg)
  have finite (i : I) : (B i).Finite :=
    finite_large_neighborhoods G rayless (fun S => S ∈ U i)
      (fun _ _ h k => infinite_of_mem_free_ultrafilter (U i) (free i) (inter_mem h k))
  have clean : (⋃ i, B i)ᶜ ∈ cocardinal V reg := by
    rw [Set.compl_iUnion]
    exact (cardinal_iInter_mem width).mpr (fun i => (finite i).compl_mem_cocardinal)
  have safe (j : J) (x : V) (hx : x ∈ (⋃ i, B i)ᶜ) :
      G.neighborSet x ∉ U (row j) := fun bad => hx (Set.mem_iUnion.mpr ⟨row j,bad⟩)
  obtain ⟨S,_,ind,hit⟩ := independent_hitting_set_of_ultrafilters ma G rayless _ T
    (fun j => U (row j)) (fun j => uniform (row j) clean) large safe
  exact ⟨S,ind,hit⟩

end OrdinalRay

#print axioms OrdinalRay.independent_hitting_grouped_uniform_targets
