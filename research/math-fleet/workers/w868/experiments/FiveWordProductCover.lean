import W868Draft.FiveWordProductRetraction
import W868Draft.ReducedOddSupport

/-!
# FiveWordProductCover

The countable triangle-free cover of reduced products of five-word finite boxes.
-/

namespace W868.FiveWordRamsey

open W868.ReducedGraphs

/-- Even for filters without a countable transversal, the finite-box
construction always has an external countable triangle-free cover. -/
theorem product_countably_coverable {I : Type*} (F : Filter I) [F.NeBot] (dim : I → ℕ) :
    Erdos595.IsCountableUnionOfTriangleFree (reduced F (fun i => boxGraph (dim i))) := by
  apply reduced_odd_support_cover F (fun i => boxGraph (dim i)) (fun _ x => x.val) 5
  intro i x y edge
  have rev : (x.val-y.val).support = (y.val-x.val).support := by
    ext j
    simp [Finsupp.mem_support_iff,Finsupp.sub_apply,sub_eq_zero,ne_comm]
  change PositiveVector x.val y.val ∨ PositiveVector y.val x.val at edge
  rcases edge with h | h
  · rw [positive_support_card h]
    decide
  · rw [rev,positive_support_card h]
    decide

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.product_countably_coverable
