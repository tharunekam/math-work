import FiniteEndForest
import Mathlib.Order.Extension.Well
import Mathlib.SetTheory.Ordinal.Arithmetic

namespace OrdinalRay

open Set Ordinal Cardinal
open scoped Cardinal

/-- A chain-free forest admits distinct ordinal labels strictly increasing
towards its roots, all below the successor of the vertex cardinality. -/
theorem FiniteAncestorOrder.distinct_ordinal_labels {V : Type} (t : FiniteAncestorOrder V)
    (no : ¬ t.hasInfiniteChain) :
    ∃ e : V ↪ (Order.succ #V).ord.ToType, ∀ x y, t.lt x y → e x < e y := by
  classical
  let : PartialOrder V := t.toPartialOrder
  have wf : WellFounded t.lt := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    refine ⟨?_⟩
    rintro ⟨f,desc⟩
    have down : StrictAnti f := strictAnti_nat_of_succ_lt desc
    exact no ⟨f,down.injective,fun i j h => Or.inr (down h).le⟩
  obtain ⟨s,inc,well⟩ := WellFounded.exists_well_order_ge t.lt
  have bound : Ordinal.type s < (Order.succ #V).ord := by
    apply Cardinal.lt_ord.mpr
    simpa only [Ordinal.card_type] using Order.lt_succ (#V)
  let K := (Order.succ #V).ord.ToType
  obtain ⟨e⟩ : Nonempty (s ↪r (fun x y : K => x < y)) :=
    Ordinal.type_le_iff'.mp (bound.le.trans_eq (Ordinal.type_toType _).symm)
  exact ⟨e.toEmbedding,fun x y xy => e.map_rel_iff.mpr (inc x y xy)⟩

/-- Label each vertex by the finite set of ordinal labels of its ancestors.
A descendant adds only labels below all the old ones. This embeds the
entire chain-free forest into a fixed, itself chain-free, forest. -/
theorem FiniteAncestorOrder.embeds_in_finite_end_forest {V : Type} (t : FiniteAncestorOrder V)
    (no : ¬ t.hasInfiniteChain) :
    ∃ e : V ↪ Finset (Order.succ #V).ord.ToType,
      ∀ x y, FiniteEndExtension (e x) (e y) ↔ t.le x y := by
  classical
  let : PartialOrder V := t.toPartialOrder
  obtain ⟨label,incr⟩ := t.distinct_ordinal_labels no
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

end OrdinalRay

#print axioms OrdinalRay.FiniteAncestorOrder.distinct_ordinal_labels
#print axioms OrdinalRay.FiniteAncestorOrder.embeds_in_finite_end_forest
