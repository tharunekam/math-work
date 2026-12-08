import FiniteEndForest
import Mathlib.Order.Extension.Well
import Mathlib.SetTheory.Ordinal.Arithmetic

/-! Ordinal labelings and end-extension embeddings for finite-ancestor forests. -/

namespace OrdinalRay

open Set Ordinal Cardinal
open scoped Cardinal

/-- Use a well-order extending the descendant relation as the alphabet.
Its order type has exactly the cardinality of the original vertex set. -/
theorem FiniteAncestorOrder.exact_size_ordinal_labels {V : Type} (t : FiniteAncestorOrder V)
    (no : ¬ t.hasInfiniteChain) :
    ∃ θ : Ordinal.{0}, θ.card = #V ∧
      ∃ e : V ↪ θ.ToType, ∀ x y, t.lt x y → e x < e y := by
  classical
  let : PartialOrder V := t.toPartialOrder
  have wf : WellFounded t.lt := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    refine ⟨?_⟩
    rintro ⟨f,desc⟩
    have down : StrictAnti f := strictAnti_nat_of_succ_lt desc
    exact no ⟨f,down.injective,fun i j h => Or.inr (down h).le⟩
  letI : IsWellFounded V t.lt := ⟨wf⟩
  obtain ⟨s,inc,well⟩ := IsWellFounded.exists_well_order_ge t.lt
  letI : IsWellOrder V s := well
  let θ := Ordinal.type s
  obtain ⟨e⟩ : Nonempty (s ↪r (fun x y : θ.ToType => x < y)) :=
    Ordinal.type_le_iff'.mp (Ordinal.type_toType θ).symm.le
  exact ⟨θ,Ordinal.card_type s,e.toEmbedding,fun x y xy => e.map_rel_iff.mpr (inc x y xy)⟩

/-- A chain-free forest admits distinct labels in the successor initial ordinal. -/
theorem FiniteAncestorOrder.distinct_ordinal_labels {V : Type} (t : FiniteAncestorOrder V)
    (no : ¬ t.hasInfiniteChain) :
    ∃ e : V ↪ (Order.succ #V).ord.ToType, ∀ x y, t.lt x y → e x < e y := by
  obtain ⟨θ,size,e,inc⟩ := t.exact_size_ordinal_labels no
  have bound : θ < (Order.succ #V).ord := Cardinal.lt_ord.mpr (size.trans_lt (Order.lt_succ _))
  let A := (Order.succ #V).ord.ToType
  obtain ⟨f⟩ : Nonempty ((fun x y : θ.ToType => x < y) ↪r (fun x y : A => x < y)) :=
    Ordinal.type_le_iff'.mp ((Ordinal.type_toType θ).le.trans (bound.le.trans_eq (Ordinal.type_toType _).symm))
  exact ⟨e.trans f.toEmbedding,fun x y xy => f.map_rel_iff.mpr (inc x y xy)⟩

/-- The finite set of ancestors converts any strictly increasing labelling into
an embedding preserving and reflecting end-extension. -/
theorem FiniteAncestorOrder.end_embedding_of_labels {V A : Type} [LinearOrder A]
    (t : FiniteAncestorOrder V) (label : V ↪ A) (incr : ∀ x y, t.lt x y → label x < label y) :
    ∃ e : V ↪ Finset A, ∀ x y, FiniteEndExtension (e x) (e y) ↔ t.le x y := by
  classical
  let : PartialOrder V := t.toPartialOrder
  let U (x : V) := (t.upper_finite x).toFinset
  let code (x : V) := (U x).map label
  have member (x y : V) : label y ∈ code x ↔ t.le x y := by simp [code,U]
  have law (x y : V) : FiniteEndExtension (code x) (code y) ↔ t.le x y := by
    constructor
    · intro extn
      exact (member x y).mp (extn.1 ((member y y).mpr (t.le_refl y)))
    · intro xy
      constructor
      · intro z hz
        obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
        exact (member x w).mpr (t.le_trans _ _ _ xy ((t.upper_finite y).mem_toFinset.mp hw))
      · intro z hz fresh a ha
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
        have xu : t.le x u := (t.upper_finite x).mem_toFinset.mp hu
        have yv : t.le y v := (t.upper_finite y).mem_toFinset.mp hv
        have n : ¬ t.le y u := fun h => fresh ((member y u).mpr h)
        have uy : t.lt u y := lt_of_le_not_ge ((t.upper_chain x u y xu xy).resolve_right n) n
        exact incr u v (uy.trans_le yv)
  have injective : Function.Injective code := by
    intro x y eq
    have xy : t.le x y := (member x y).mp (eq ▸ (member y y).mpr (t.le_refl y))
    have yx : t.le y x := (member y x).mp (eq ▸ (member x x).mpr (t.le_refl x))
    exact t.le_antisymm _ _ xy yx
  exact ⟨⟨code,injective⟩,law⟩

/-- Embed the whole forest into the fixed successor-ordinal alphabet. -/
theorem FiniteAncestorOrder.embeds_in_finite_end_forest {V : Type} (t : FiniteAncestorOrder V)
    (no : ¬ t.hasInfiniteChain) :
    ∃ e : V ↪ Finset (Order.succ #V).ord.ToType,
      ∀ x y, FiniteEndExtension (e x) (e y) ↔ t.le x y := by
  obtain ⟨label,inc⟩ := t.distinct_ordinal_labels no
  exact t.end_embedding_of_labels label inc

end OrdinalRay

#print axioms OrdinalRay.FiniteAncestorOrder.exact_size_ordinal_labels
#print axioms OrdinalRay.FiniteAncestorOrder.distinct_ordinal_labels
#print axioms OrdinalRay.FiniteAncestorOrder.end_embedding_of_labels
#print axioms OrdinalRay.FiniteAncestorOrder.embeds_in_finite_end_forest
