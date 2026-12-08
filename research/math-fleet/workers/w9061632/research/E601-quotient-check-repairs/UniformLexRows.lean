import CanonicalEHM

/-! Upper bounds on lexicographic subsets from uniform bounds on their rows. -/

namespace OrdinalRay

open Cardinal Ordinal Set

/-- A subset of a lexicographic product embeds into the uniform product
whose row has type A, provided each of its original row sections embeds
into A. The outer well-order may have arbitrary cardinality. -/
theorem lex_subset_type_le_uniform_rows {I X : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder X] [WellFoundedLT X] (S : Set (I ×ₗ X)) (A : Ordinal.{0})
    (rows : ∀ i : I, typeLT ({x : X | toLex (i,x) ∈ S} : Set X) ≤ A) :
    typeLT S ≤ A * typeLT I := by
  classical
  let B (i : I) := ({x : X | toLex (i,x) ∈ S} : Set X)
  have emb (i : I) : Nonempty ((fun x y : B i => x < y) ↪r (fun x y : A.ToType => x < y)) := by
    apply Ordinal.type_le_iff'.mp
    simpa only [Ordinal.type_toType] using rows i
  let e (i : I) := (emb i).some
  let f : S → I ×ₗ A.ToType := fun x =>
    toLex ((ofLex x.val).1, e _ ⟨(ofLex x.val).2, x.property⟩)
  have increasing : StrictMono f := by
    rintro ⟨⟨i,x⟩, hx⟩ ⟨⟨j,y⟩, hy⟩ edge
    change Prod.Lex (· < ·) (· < ·) (i,x) (j,y) at edge
    cases edge with
    | left _ _ lt => exact Prod.Lex.left _ _ lt
    | right _ lt =>
      exact Prod.Lex.right _ ((e _).map_rel_iff.mpr
        (show (⟨x,hx⟩ : B _) < ⟨y,hy⟩ from lt))
  exact ((RelEmbedding.ofMonotone f (fun _ _ h => increasing h)).ordinal_type_le).trans_eq
    (by rw [OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType])

end OrdinalRay

#print axioms OrdinalRay.lex_subset_type_le_uniform_rows
