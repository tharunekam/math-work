import InitialOrderCopyInSubset

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

universe u

/-- Every full-cardinality subset of the ordinal contains a copy of the whole order. -/
def FullSubsetContainsOrderCopy (α : Ordinal.{u}) : Prop :=
  ∀ A : Set α.ToType, α.card ≤ #A →
    ∃ f : (fun x y : α.ToType => x < y) ↪r (fun x y : α.ToType => x < y),
      ∀ x, f x ∈ A

/-- Full cardinality alone suffices to extract the order type exactly for the
initial ordinals. For a larger order type, the proper initial segment at its
initial cardinal has full cardinality and admits no copy of the whole order. -/
theorem full_subset_contains_order_copy_iff (α : Ordinal.{u}) :
    FullSubsetContainsOrderCopy α ↔ α = α.card.ord := by
  constructor
  · intro full
    apply le_antisymm _ (Cardinal.ord_le.mpr le_rfl)
    apply le_of_not_gt
    intro greater
    let r := fun x y : α.ToType => x < y
    have cut : α.card.ord < Ordinal.type r := by simpa [r] using greater
    let x := Ordinal.enum r ⟨α.card.ord, cut⟩
    let A : Set α.ToType := Set.Iio x
    have typeA : typeLT A = α.card.ord :=
      (Ordinal.type_Iio_lt x).trans (Ordinal.typein_enum r cut)
    have cardA : #A = α.card := by
      simpa only [Ordinal.card_type, Cardinal.card_ord] using congrArg Ordinal.card typeA
    obtain ⟨f, inside⟩ := full A cardA.ge
    let g : r ↪r (fun x y : A => x < y) :=
      { toEmbedding :=
          { toFun := fun z => ⟨f z, inside z⟩
            inj' := fun _ _ eq => f.injective (congrArg Subtype.val eq) }
        map_rel_iff' := f.map_rel_iff }
    have too : α ≤ α.card.ord := (Ordinal.type_toType α).ge.trans
      (g.ordinal_type_le.trans_eq typeA)
    exact greater.not_ge too
  · intro initial
    rw [initial]
    intro A size
    exact initial_order_copy_in_full_set α.card A (by simpa only [Cardinal.card_ord] using size)

end OrdinalRay

#print axioms OrdinalRay.full_subset_contains_order_copy_iff
