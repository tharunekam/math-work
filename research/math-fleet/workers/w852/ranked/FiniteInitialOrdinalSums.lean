import FiniteInitialPresentation

namespace OrdinalRay

open Cardinal Ordinal
open scoped Cardinal

/-- Every graph on a finite ordinal sum of arbitrary infinite initial
ordinals has a ray or an independent set of the entire prescribed order type. -/
theorem at_finite_ordered_sum_of_infinite_initial_ordinals (ks : List Cardinal.{0})
    (inf : ∀ k ∈ ks, ℵ₀ ≤ k) :
    Erdos601.HasPathOrIndepSetOfType (ks.foldr (fun k α => k.ord + α) 0) := by
  obtain ⟨X,r,w,val,⟨m⟩⟩ := list_of_initial_ordinals_has_presentation ks inf
  let : IsWellOrder X r := w
  exact val ▸ at_finite_initial_presentation m

end OrdinalRay

#print axioms OrdinalRay.at_finite_ordered_sum_of_infinite_initial_ordinals
