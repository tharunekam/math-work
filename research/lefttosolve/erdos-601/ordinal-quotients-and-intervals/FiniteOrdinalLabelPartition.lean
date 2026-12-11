import OrdinalForestLabels
import ForestAntichainPartition

/-! # Partitions induced by finite ordinal labels -/

namespace OrdinalRay

open Ordinal Cardinal Set SimpleGraph Erdos601
open scoped Cardinal

/-- Any injectively labelled subset of a finite-ancestor forest inherits
a finite-ancestor forest order. -/
def FiniteAncestorOrder.pullback {V W : Type} (t : FiniteAncestorOrder W) (e : V ↪ W) :
    FiniteAncestorOrder V where
  le x y := t.le (e x) (e y)
  lt x y := t.lt (e x) (e y)
  lt_iff_le_not_ge _ _ := t.lt_iff_le_not_ge _ _
  le_refl _ := t.le_refl _
  le_trans _ _ _ := t.le_trans _ _ _
  le_antisymm _ _ h h' := e.injective (t.le_antisymm _ _ h h')
  upper_chain _ _ _ := t.upper_chain _ _ _
  upper_finite x := (t.upper_finite (e x)).preimage e.injective.injOn

theorem FiniteAncestorOrder.pullback_no_infinite_chain {V W : Type} (t : FiniteAncestorOrder W)
    (e : V ↪ W) (no : ¬ t.hasInfiniteChain) : ¬ (t.pullback e).hasInfiniteChain := by
  rintro ⟨f,inj,all⟩
  exact no ⟨fun n => e (f n),e.injective.comp inj,all⟩

/-- A single explicit rayless test graph suffices at each cardinality.
No side condition on the labelling is required. Its vertices are the
finite subsets of the successor initial ordinal and comparability is
descending end-extension. -/
theorem ordinal_partition_iff_finite_ordinal_labels {V : Type} [LinearOrder V] [WellFoundedLT V]
    (β : Ordinal.{0}) :
    (∀ G : SimpleGraph V, HasRay G ∨ β ∈ independentSpectrum G) ↔
    ∀ e : V ↪ Finset (Order.succ #V).ord.ToType,
      ∃ S : Set V, IsAntichain (fun x y => FiniteEndExtension (e x) (e y)) S ∧ typeLT S = β := by
  classical
  rw [ordinal_ray_partition_iff_forest_antichain]
  constructor
  · intro all e
    let T := finiteEndForest (Order.succ #V).ord.ToType
    exact (all (T.pullback e)).resolve_left (T.pullback_no_infinite_chain e (finiteEndForest_no_infinite_chain _))
  · intro every t
    by_cases chain : t.hasInfiniteChain
    · exact Or.inl chain
    · obtain ⟨e,law⟩ := t.embeds_in_finite_end_forest chain
      obtain ⟨S,anti,eq⟩ := every e
      exact Or.inr ⟨S,fun x hx y hy ne xy => anti hx hy ne ((law x y).mpr xy),eq⟩

/-- The registered Erdős 601 property in terms of finite ordinal labels. -/
theorem erdos601_iff_finite_ordinal_labels (α : Ordinal.{0}) :
    HasPathOrIndepSetOfType α ↔
    ∀ e : α.ToType ↪ Finset (Order.succ α.card).ord.ToType,
      ∃ S : Set α.ToType, IsAntichain (fun x y => FiniteEndExtension (e x) (e y)) S ∧ typeLT S = α := by
  let Q (κ : Cardinal.{0}) := ∀ e : α.ToType ↪ Finset (Order.succ κ).ord.ToType,
    ∃ S : Set α.ToType, IsAntichain (fun x y => FiniteEndExtension (e x) (e y)) S ∧ typeLT S = α
  change HasPathOrIndepSetOfType α ↔ Q α.card
  have h : HasPathOrIndepSetOfType α ↔ Q (#α.ToType) :=
    ordinal_partition_iff_finite_ordinal_labels (V := α.ToType) α
  exact (congrArg (fun κ => HasPathOrIndepSetOfType α ↔ Q κ) (Cardinal.mk_toType α)) ▸ h

end OrdinalRay

#print axioms OrdinalRay.FiniteAncestorOrder.pullback
#print axioms OrdinalRay.FiniteAncestorOrder.pullback_no_infinite_chain
#print axioms OrdinalRay.ordinal_partition_iff_finite_ordinal_labels
#print axioms OrdinalRay.erdos601_iff_finite_ordinal_labels
