import IndependentHittingSets
import Mathlib.Order.Filter.Cocardinal

namespace OrdinalRay

open Set SimpleGraph Filter Cardinal
open scoped Cardinal

/-- A uniform ultrafilter can be concentrated on any set of size at least the
specified regular cardinal. The ultrafilter contains all sets of small complement. -/
theorem uniform_ultrafilter_on_reservoir {V : Type} {κ : Cardinal} (reg : κ.IsRegular)
    (A : Set V) (large : κ ≤ #A) :
    ∃ U : Ultrafilter V, (U : Filter V) ≤ cocardinal V reg ∧ A ∈ U := by
  let L := cocardinal V reg ⊓ principal A
  have : L.NeBot := cocardinal_inf_principal_neBot_iff.mpr large
  obtain ⟨U,sub⟩ := Ultrafilter.exists_le L
  exact ⟨U,sub.trans inf_le_left,
    (show (U : Filter V) ≤ principal A from sub.trans inf_le_right) (by simp)⟩

/-- Martin's axiom for the actual number of requests yields one independent set
meeting every reservoir. Each reservoir may have an arbitrary position and arbitrary
overlap with the others; its cardinality must reach a regular cardinal greater
than the number of requests. -/
theorem independent_hitting_large_reservoirs {V I : Type} (ma : MartinAxiomFor I)
    {κ : Cardinal} (reg : κ.IsRegular) (width : #I < κ)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) (A : I → Set V) (large : ∀ i, κ ≤ #(A i)) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty := by
  classical
  choose U uniform onA using fun i => uniform_ultrafilter_on_reservoir reg (A i) (large i)
  have free (i : I) : (U i : Filter V) ≤ cofinite := by
    apply (uniform i).trans
    intro T hT
    have h := (mem_cofinite.mp hT).compl_mem_cocardinal (hreg := reg)
    simpa using h
  obtain ⟨B,finite,hit⟩ := independent_hitting_set_of_small_blocker_union ma G rayless A U free onA
  have clean : (⋃ j, B j)ᶜ ∈ cocardinal V reg := by
    rw [Set.compl_iUnion]
    exact (cardinal_iInter_mem width).mpr (fun j => (finite j).compl_mem_cocardinal)
  obtain ⟨S,_,ind,targets⟩ := hit (fun i => uniform i clean)
  exact ⟨S,ind,targets⟩

/-- In ZFC every countable sequence of uncountable reservoirs in a rayless graph
can be met by one independent set. No local bound on degrees is needed. -/
theorem independent_hitting_countably_many_uncountable_sets {V : Type} (G : SimpleGraph V)
    (rayless : ¬ HasRay G) (A : ℕ → Set V) (large : ∀ i, ¬ (A i).Countable) :
    ∃ S : Set V, G.IsIndepSet S ∧ ∀ i, (S ∩ A i).Nonempty := by
  apply independent_hitting_large_reservoirs martinAxiomFor_nat Cardinal.isRegular_aleph_one
    (by simp) G rayless A
  intro i
  exact not_lt.mp (fun h => large i (Cardinal.le_aleph0_iff_set_countable.mp
    (Cardinal.lt_aleph_one_iff.mp h)))

end OrdinalRay

#print axioms OrdinalRay.uniform_ultrafilter_on_reservoir
#print axioms OrdinalRay.independent_hitting_large_reservoirs
#print axioms OrdinalRay.independent_hitting_countably_many_uncountable_sets
