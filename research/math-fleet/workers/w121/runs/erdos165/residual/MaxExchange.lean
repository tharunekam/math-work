import Residual

namespace Erdos165.Residual

variable {V : Type*} [DecidableEq V] (E : V → V → Prop) [DecidableRel E]

/-- Vertices of S touched by the proposed replacement X. -/
def support (S X : Finset V) : Finset V := S.filter (fun v => ∃ x ∈ X, E v x)

/-- Replacing the touched vertices of a largest independent set cannot increase
its cardinality. This controls every independent subset of an outside neighborhood. -/
theorem exchange_le_support (symm : ∀ u v, E u v → E v u)
    {vertices S X : Finset V} (hS : S ⊆ vertices) (hX : X ⊆ vertices)
    (d : Disjoint S X) (hiS : Independent E S) (hiX : Independent E X)
    (maximal : ∀ T ⊆ vertices, Independent E T → T.card ≤ S.card) :
    X.card ≤ (support E S X).card := by
  let P := support E S X
  let K := S \ P
  have left : K ⊆ S := Finset.sdiff_subset
  have independent : Independent E (K ∪ X) := by
    intro u hu v hv ne
    rcases Finset.mem_union.mp hu with ku | xu <;> rcases Finset.mem_union.mp hv with kv | xv
    · exact hiS _ (left ku) _ (left kv) ne
    · intro edge
      exact (Finset.mem_sdiff.mp ku).2 (Finset.mem_filter.mpr ⟨left ku, v, xv, edge⟩)
    · intro edge
      exact (Finset.mem_sdiff.mp kv).2 (Finset.mem_filter.mpr ⟨left kv, u, xu, symm _ _ edge⟩)
    · exact hiX _ xu _ xv ne
  have maxcard := maximal (K ∪ X) (Finset.union_subset (left.trans hS) hX) independent
  have d' : Disjoint K X := Finset.disjoint_left.mpr
    (fun u hu hx => Finset.disjoint_left.mp d (left hu) hx)
  rw [Finset.card_union_of_disjoint d'] at maxcard
  have sub : P ⊆ S := Finset.filter_subset _ _
  have sum : K.card + P.card = S.card := Finset.card_sdiff_add_card_eq_card sub
  change X.card ≤ P.card
  omega

end Erdos165.Residual
#print axioms Erdos165.Residual.exchange_le_support
