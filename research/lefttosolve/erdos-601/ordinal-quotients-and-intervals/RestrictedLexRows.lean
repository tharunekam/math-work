import UniformLexRows
import SmallIndexOrdinalProduct

/-! # Order types of restricted lexicographic rows -/

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

/-- A selected suborder of S that uses only an index set J embeds into
J times a uniform row bound. The bounds use the original sections of S. -/
theorem type_lex_suborder_le_restricted_rows {I X : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder X] [WellFoundedLT X] (S : Set (I ×ₗ X)) (T : Set S) (J : Set I)
    (covers : ∀ z : T, (ofLex z.val.val).1 ∈ J) (A : Ordinal.{0})
    (rows : ∀ i : J, typeLT ({x : X | toLex (i.val,x) ∈ S} : Set X) ≤ A) :
    typeLT T ≤ A * typeLT J := by
  classical
  let B (i : I) := ({x : X | toLex (i,x) ∈ S} : Set X)
  have emb (i : J) : Nonempty ((fun x y : B i.val => x < y) ↪r (fun x y : A.ToType => x < y)) := by
    apply Ordinal.type_le_iff'.mp
    simpa only [Ordinal.type_toType] using rows i
  let e (i : J) := (emb i).some
  let f : T → J ×ₗ A.ToType := fun z =>
    toLex (⟨(ofLex z.val.val).1, covers z⟩,
      e ⟨(ofLex z.val.val).1, covers z⟩ ⟨(ofLex z.val.val).2, z.val.property⟩)
  have increasing : StrictMono f := by
    rintro ⟨⟨⟨i,x⟩, hx⟩, hz⟩ ⟨⟨⟨j,y⟩, hy⟩, hw⟩ edge
    change Prod.Lex (· < ·) (· < ·) (i,x) (j,y) at edge
    cases edge with
    | left _ _ lt => exact Prod.Lex.left _ _ lt
    | right _ lt =>
      exact Prod.Lex.right _ ((e _).map_rel_iff.mpr
        (show (⟨x,hx⟩ : B _) < ⟨y,hy⟩ from lt))
  exact ((RelEmbedding.ofMonotone f (fun _ _ h => increasing h)).ordinal_type_le).trans_eq
    (by rw [OMA.Erdos601EHM.typeLT_prodLex, Ordinal.type_toType])

/-- When all index initial segments are smaller than cof(κ) and all rows
are shorter than κ, the whole lexicographic subset has type at most κ.
The total number of rows can itself equal cof(κ). -/
theorem type_le_principal_of_small_index_prefixes {I X : Type} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder X] [WellFoundedLT X] (S : Set (I ×ₗ X)) (κ : Ordinal.{0}) (pos : 0 < κ)
    (closed : Ordinal.IsPrincipal (· + ·) κ)
    (prefixSmall : ∀ i : I, #(Set.Iic i) < κ.cof)
    (rows : ∀ i : I, typeLT ({x : X | toLex (i,x) ∈ S} : Set X) < κ) :
    typeLT S ≤ κ := by
  apply le_of_not_gt
  intro larger
  obtain ⟨z, atK⟩ := Ordinal.typein_surj (fun x y : S => x < y) larger
  let J := Set.Iic (ofLex z.val).1
  let F (i : J) := typeLT ({x : X | toLex (i.val,x) ∈ S} : Set X)
  have smallJ : #J < κ.cof := prefixSmall _
  have upper : (⨆ i, F i) < κ := Ordinal.iSup_lt_of_lt_cof smallJ (fun i => rows i.val)
  have covers (p : Set.Iio z) : (ofLex p.val.val).1 ∈ J := by
    have earlier : Prod.Lex (· < ·) (· < ·) (ofLex p.val.val) (ofLex z.val) := p.property
    rcases Prod.lex_iff.mp earlier with lt | ⟨eq, _⟩
    · exact lt.le
    · exact eq.le
  have shorter := type_lex_suborder_le_restricted_rows S (Set.Iio z) J covers _
    (Ordinal.le_iSup F)
  have smallType : (typeLT J).card < κ.cof := by simpa only [Ordinal.card_type] using smallJ
  have less := shorter.trans_lt (mul_lt_principal_of_small_index pos closed upper _ smallType)
  rw [Ordinal.type_Iio_lt, atK] at less
  exact less.false

end OrdinalRay

#print axioms OrdinalRay.type_lex_suborder_le_restricted_rows
#print axioms OrdinalRay.type_le_principal_of_small_index_prefixes
