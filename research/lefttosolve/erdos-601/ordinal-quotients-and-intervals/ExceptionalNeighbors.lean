import RegularCliqueExtensions

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- In a graph omitting a κ-sized independent set, fewer than κ vertices of
any set A have fewer than κ neighbors inside A, for regular κ. -/
theorem few_low_relative_degrees {V : Type} {κ : Cardinal} (reg : κ.IsRegular)
    (G : SimpleGraph V) (A : Set V) (absent : ∀ S ⊆ A, κ ≤ #S → ¬ G.IsIndepSet S) :
    #({x ∈ A | #(A ∩ G.neighborSet x : Set V) < κ} : Set V) < κ := by
  let B := {x ∈ A | #(A ∩ G.neighborSet x : Set V) < κ}
  apply lt_of_not_ge
  intro many
  rcases full_independent_or_large_relative_neighborhood reg G B many with
    ⟨S,sub,big,ind⟩ | ⟨x,hx,high⟩
  · exact absent S (fun y hy => (sub hy).1) big ind
  · exact (hx.2).not_ge (high.trans (Cardinal.mk_le_mk_of_subset (fun y hy => ⟨hy.1.1,hy.2⟩)))

end OrdinalRay

#print axioms OrdinalRay.few_low_relative_degrees
