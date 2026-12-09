import Ray
import FormalConjectures.ErdosProblems.«601»

/-! Restrict a rayless graph along an embedding of a positive ordinal. -/

namespace OrdinalRay

open Set Cardinal Ordinal SimpleGraph

/-- Pull a ray-free graph back along an injection. A positive ordinal supplies a
full order copy in the parameter space whose image is independent in the graph. -/
theorem independent_order_copy_on_injection (α : Ordinal.{0})
    (good : Erdos601.HasPathOrIndepSetOfType α) {V : Type} (G : SimpleGraph V)
    (noRay : ¬ HasRay G) (put : α.ToType ↪ V) :
    ∃ f : (fun x y : α.ToType => x < y) ↪r (fun x y : α.ToType => x < y),
      ∀ x y, x ≠ y → ¬ G.Adj (put (f x)) (put (f y)) := by
  classical
  rcases good (G.comap put) with ⟨g, inj, path⟩ | ⟨S, independent, value⟩
  · exact (noRay ⟨fun n => put (g n), put.injective.comp inj, path⟩).elim
  · let q := (Ordinal.type_eq.mp ((Ordinal.type_toType α).trans value.symm)).some
    let f := q.toRelEmbedding.trans (Subtype.relEmbedding (fun x y : α.ToType => x < y) (· ∈ S))
    refine ⟨f, ?_⟩
    intro x y ne
    exact (isIndepSet_iff _).mp independent (q x).property (q y).property
      (fun h => ne (f.injective h))

end OrdinalRay

#print axioms OrdinalRay.independent_order_copy_on_injection
