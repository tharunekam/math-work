import FiniteInitialPresentation

/-! Close finite initial-ordinal block presentations under left addition and
obtain the ray partition property at the sum of any finite list of infinite
initial ordinals. Ordinal addition is ordered from left to right. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- Prepending one infinite initial ordinal to a presented order preserves the
presentation, even if the cardinalities of the previous blocks are unbounded
below the new one or equal to it. -/
noncomputable def prepend_initial_presentation {X : Type} {r : X → X → Prop}
    (κ : Cardinal.{0}) (hk : ℵ₀ ≤ κ) (tail : FiniteInitialPresentation X r) :
    FiniteInitialPresentation (κ.ord.ToType ⊕ X) (Sum.Lex (fun a b => a < b) r) := by
  classical
  letI : Fintype tail.Idx := tail.finite
  let l := fun a b : κ.ord.ToType => a < b
  let sz : Unit ⊕ tail.Idx → Cardinal.{0} := Sum.elim (fun _ => κ) tail.size
  let incl : ∀ i, (sz i).ord.ToType ↪ (κ.ord.ToType ⊕ X)
    | .inl _ => (RelEmbedding.sumLexInl l r).toEmbedding
    | .inr i => (tail.put i).trans (RelEmbedding.sumLexInr l r).toEmbedding
  refine { Idx := Unit ⊕ tail.Idx, finite := inferInstance, size := sz, infinite := ?_,
    put := incl, disjoint := ?_, assemble := ?_ }
  · intro i
    cases i with
    | inl u => exact hk
    | inr i => exact tail.infinite i
  · intro i j different
    cases i with
    | inl u =>
      cases j with
      | inl v => exact (different (congrArg Sum.inl (Subsingleton.elim u v))).elim
      | inr j =>
        apply Set.disjoint_left.mpr
        rintro _ ⟨x,rfl⟩ ⟨y,he⟩
        exact Sum.noConfusion (show Sum.inr (tail.put j y) = Sum.inl x from he)
    | inr i =>
      cases j with
      | inl v =>
        apply Set.disjoint_left.mpr
        rintro _ ⟨x,rfl⟩ ⟨y,he⟩
        exact Sum.noConfusion (show Sum.inl y = Sum.inr (tail.put i x) from he)
      | inr j =>
        apply Set.disjoint_left.mpr
        rintro _ ⟨x,rfl⟩ ⟨y,he⟩
        have eq : tail.put j y = tail.put i x := Sum.inr.inj he
        exact Set.disjoint_left.mp (tail.disjoint i j (fun h => different (congrArg Sum.inr h)))
          ⟨x,rfl⟩ ⟨y,eq⟩
  · intro P parts
    obtain ⟨f, hf⟩ := parts (.inl ())
    obtain ⟨g, hg⟩ := tail.assemble (Sum.inr ⁻¹' P) (fun i => parts (.inr i))
    refine ⟨f.sumLexMap g, ?_⟩
    intro z
    cases z with
    | inl x => exact hf x
    | inr y => exact hg y

/-- An ordinal can be realized by a concrete well-order carrying a finite
initial-block presentation. -/
def HasFiniteInitialPresentation (α : Ordinal.{0}) : Prop :=
  ∃ (X : Type) (r : X → X → Prop) (w : IsWellOrder X r),
    @Ordinal.type X r w = α ∧ Nonempty (FiniteInitialPresentation X r)

/-- The empty sum has an empty index set and an empty carrier. -/
theorem zero_has_finite_initial_presentation : HasFiniteInitialPresentation 0 := by
  classical
  let X := (0 : Ordinal.{0}).ToType
  let r := fun x y : X => x < y
  refine ⟨X,r,inferInstance,Ordinal.type_toType _,⟨?_⟩⟩
  exact { Idx := Empty, finite := inferInstance, size := fun i => nomatch i,
    infinite := fun i => nomatch i, put := fun i => nomatch i,
    disjoint := fun i => nomatch i,
    assemble := fun _ _ => ⟨RelEmbedding.refl _, fun x => isEmptyElim x⟩ }

/-- A finite ordered sum, in the original list order, has a block presentation. -/
theorem list_of_initial_ordinals_has_presentation (ks : List Cardinal.{0})
    (inf : ∀ k ∈ ks, ℵ₀ ≤ k) :
    HasFiniteInitialPresentation (ks.foldr (fun k α => k.ord + α) 0) := by
  induction ks with
  | nil => exact zero_has_finite_initial_presentation
  | cons k ks ih =>
    obtain ⟨X,r,w,val,⟨m⟩⟩ := ih (fun a ha => inf a (.tail _ ha))
    letI : IsWellOrder X r := w
    let l := fun a b : k.ord.ToType => a < b
    refine ⟨k.ord.ToType ⊕ X, Sum.Lex l r, inferInstance, ?_,
      ⟨prepend_initial_presentation k (inf k (.head _)) m⟩⟩
    change Ordinal.type (Sum.Lex (fun a b : k.ord.ToType => a < b) r) =
      k.ord + ks.foldr (fun c α => c.ord + α) 0
    rw [Ordinal.type_sum_lex, Ordinal.type_toType, val]

/-- Every graph on a finite ordinal sum of arbitrary infinite initial
ordinals has a ray or an independent set of the entire prescribed order type. -/
theorem at_finite_ordered_sum_of_infinite_initial_ordinals (ks : List Cardinal.{0})
    (inf : ∀ k ∈ ks, ℵ₀ ≤ k) :
    Erdos601.HasPathOrIndepSetOfType (ks.foldr (fun k α => k.ord + α) 0) := by
  obtain ⟨X,r,w,val,⟨m⟩⟩ := list_of_initial_ordinals_has_presentation ks inf
  letI : IsWellOrder X r := w
  exact val ▸ at_finite_initial_presentation m

end OrdinalRay

#print axioms OrdinalRay.prepend_initial_presentation
#print axioms OrdinalRay.zero_has_finite_initial_presentation
#print axioms OrdinalRay.list_of_initial_ordinals_has_presentation
#print axioms OrdinalRay.at_finite_ordered_sum_of_infinite_initial_ordinals
