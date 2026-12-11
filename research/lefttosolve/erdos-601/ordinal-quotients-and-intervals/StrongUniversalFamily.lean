import MaskedOrdinalGraph
import RayMapEmbedding
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace OrdinalRay

open Cardinal Ordinal SimpleGraph Set
open scoped Cardinal

/-- The encoding can use an ordinal alphabet of the original cardinality. -/
theorem rayless_embeds_own_size_alphabet {V : Type} [LinearOrder V] (G : SimpleGraph V)
    (no : ¬ HasRay G) : ∃ θ : Ordinal.{0}, θ.card = #V ∧
    ∃ f : V ↪ MaskedLabel θ.ToType, ∀ x y, (maskedOrdinalGraph θ.ToType).Adj (f x) (f y) ↔ G.Adj x y := by
  obtain ⟨H,inc,noH,dom⟩ := rayless_dominating_completion G no
  obtain ⟨t,eq⟩ := forest_order_of_dominated_rayless H dom noH
  have chain : ¬ t.hasInfiniteChain := fun h => noH (eq ▸ t.ray_iff_chain.mpr h)
  obtain ⟨θ,size,labels,incLabels⟩ := t.exact_size_ordinal_labels chain
  obtain ⟨e,law⟩ := t.end_embedding_of_labels labels incLabels
  refine ⟨θ,size,embeds_induced_masked_graph G e ?_⟩
  intro x y edge
  have adj : t.graph.Adj x y := eq.symm ▸ inc edge
  exact adj.2.elim (fun h => Or.inl ((law x y).mpr h)) (fun h => Or.inr ((law y x).mpr h))

/-- Masked finite subsets over an alphabet of size at most κ use at most κ
vertices when κ is infinite. -/
theorem maskedLabel_card_le {A V : Type} [LinearOrder A] [Infinite V] (bound : #A ≤ #V) :
    #(MaskedLabel A) ≤ #V := by
  classical
  have fin {B : Type} (hb : #B ≤ #V) : #(Finset B) ≤ #V := by
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hb
    exact (Cardinal.mk_le_of_injective (Finset.map_injective e)).trans_eq (Cardinal.mk_finset_of_infinite V)
  let put (x : MaskedLabel A) : Finset A × Finset (Finset A) := (x.1,x.2.val)
  have inj : Function.Injective put := by
    rintro ⟨s,p⟩ ⟨t,q⟩ eq
    obtain rfl : s = t := congrArg Prod.fst eq
    have same : p = q := Subtype.ext (congrArg Prod.snd eq)
    cases same
    rfl
  refine (Cardinal.mk_le_of_injective inj).trans ?_
  rw [Cardinal.mk_prod]
  simpa only [Cardinal.lift_id] using (mul_le_mul' (fin bound) (fin (fin bound))).trans_eq (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk V))

/-- A family of κ⁺ rayless graphs on the original κ vertices suffices
for all induced embeddings. Its index is literally the successor initial
ordinal, and each graph is a masked-label host with isolates added. -/
theorem rayless_strong_universal_family {V : Type} [LinearOrder V] [Infinite V] :
    ∃ H : (Order.succ #V).ord.ToType → SimpleGraph V, (∀ i, ¬ HasRay (H i)) ∧
      ∀ G : SimpleGraph V, ¬ HasRay G → ∃ i, ∃ f : V ↪ V, ∀ x y, (H i).Adj (f x) (f y) ↔ G.Adj x y := by
  classical
  let Θ := (Order.succ #V).ord
  let r := (fun x y : Θ.ToType => x < y)
  let ord (i : Θ.ToType) := Ordinal.typein r i
  have small (i : Θ.ToType) : (ord i).card ≤ #V := by
    apply Order.lt_succ_iff.mp
    exact Cardinal.lt_ord.mp ((Ordinal.typein_lt_type r i).trans_eq (Ordinal.type_toType Θ))
  have fits (i : Θ.ToType) : Nonempty (MaskedLabel (ord i).ToType ↪ V) := by
    apply (Cardinal.le_def _ _).mp
    apply maskedLabel_card_le
    exact (Cardinal.mk_toType _).le.trans (small i)
  let j (i : Θ.ToType) := (fits i).some
  let H (i : Θ.ToType) := (maskedOrdinalGraph (ord i).ToType).map (j i)
  refine ⟨H,fun i ray => maskedOrdinalGraph_rayless _ ((hasRay_map_embedding_iff _ _).mp ray),?_⟩
  intro G no
  obtain ⟨θ,size,f,law⟩ := rayless_embeds_own_size_alphabet G no
  have lt : θ < Ordinal.type r := (Cardinal.lt_ord.mpr (size.trans_lt (Order.lt_succ _))).trans_eq
    (Ordinal.type_toType Θ).symm
  let i := Ordinal.enum r ⟨θ,lt⟩
  have eq : ord i = θ := Ordinal.typein_enum r _
  have inside : ∃ e : V ↪ MaskedLabel (ord i).ToType, ∀ x y,
      (maskedOrdinalGraph (ord i).ToType).Adj (e x) (e y) ↔ G.Adj x y := eq ▸ ⟨f,law⟩
  obtain ⟨e,emb⟩ := inside
  exact ⟨i,e.trans (j i),fun x y => SimpleGraph.map_adj_apply.trans (emb x y)⟩

end OrdinalRay

#print axioms OrdinalRay.rayless_embeds_own_size_alphabet
#print axioms OrdinalRay.maskedLabel_card_le
#print axioms OrdinalRay.rayless_strong_universal_family
