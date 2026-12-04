import FormalConjecturesForMathlib.SetTheory.Cardinal.SimpleGraph
import Mathlib.Order.Hom.Set

/-!
Graph and order-type interfaces for Erdős 592.

These lemmas reformulate the registered partition relation without asserting
any of the unresolved ordinal partition relations.
-/

namespace W19OrdinalCoreNarrow

open Cardinal Ordinal

universe u

/-- The finite-clique predicate agrees with the cardinal target in the
registered ordinal partition relation. -/
theorem cliqueFree_iff_no_cardinal_clique {V : Type u} (G : SimpleGraph V) (n : ℕ) :
    G.CliqueFree n ↔ ¬ ∃ S : Set V, G.IsClique S ∧ #S = (n : Cardinal) := by
  constructor
  · rintro h ⟨S, hS, hcard⟩
    obtain ⟨T, rfl, hT⟩ := Cardinal.mk_set_eq_nat_iff_finset.mp hcard
    exact h T ⟨hS, hT⟩
  · intro h T hT
    apply h
    exact ⟨(T : Set V), hT.isClique, by simp [hT.card_eq]⟩

/-- A finite blue-clique target can be replaced by an independent-set
conclusion for every graph excluding that clique. -/
theorem ordinalCardinalRamsey_nat_iff (α β : Ordinal.{u}) (n : ℕ) :
    OrdinalCardinalRamsey α β n ↔
      ∀ G : SimpleGraph α.ToType, G.CliqueFree n →
        ∃ S : Set α.ToType, G.IsIndepSet S ∧ typeLT S = β := by
  classical
  constructor
  · intro h G hG
    obtain hred | hblue := h Gᶜ G isCompl_compl.symm
    · simpa only [SimpleGraph.isClique_compl] using hred
    · exact False.elim ((cliqueFree_iff_no_cardinal_clique G n).mp hG hblue)
  · intro h red blue hcompl
    by_cases hblue : blue.CliqueFree n
    · obtain ⟨S, hS, htype⟩ := h blue hblue
      refine Or.inl ⟨S, ?_, htype⟩
      rw [hcompl.eq_compl]
      exact (SimpleGraph.isClique_compl blue).mpr hS
    · apply Or.inr
      by_contra hnone
      exact hblue ((cliqueFree_iff_no_cardinal_clique blue n).mpr hnone)

/-- The exact diagonal reformulation needed for Erdős 592. -/
theorem ordinalCardinalRamsey_triangle_iff (α : Ordinal.{u}) :
    OrdinalCardinalRamsey α α 3 ↔
      ∀ G : SimpleGraph α.ToType, G.CliqueFree 3 →
        ∃ S : Set α.ToType, G.IsIndepSet S ∧ typeLT S = α := by
  simpa using ordinalCardinalRamsey_nat_iff α α 3

/-- An order embedding preserves the order type and independence of a subset
in the pulled-back graph. -/
theorem independent_image_of_comap
    {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W]
    (e : V ↪o W) (G : SimpleGraph W) {S : Set V}
    (hS : (G.comap e).IsIndepSet S) :
    G.IsIndepSet (e '' S) ∧ typeLT (e '' S) = typeLT S := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact hS hx hy (fun hxy => hne (congrArg e hxy))
  · exact ((e.strictMono.strictMonoOn S).orderIso).ordinalType_congr.symm

/-- A partition property on an ordered carrier transfers to any carrier
containing an order-embedded copy. -/
theorem independent_property_of_orderEmbedding
    {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W]
    (e : V ↪o W) {β : Ordinal.{u}} {n : ℕ}
    (h : ∀ G : SimpleGraph V, G.CliqueFree n →
      ∃ S : Set V, G.IsIndepSet S ∧ typeLT S = β) :
    ∀ G : SimpleGraph W, G.CliqueFree n →
      ∃ S : Set W, G.IsIndepSet S ∧ typeLT S = β := by
  intro G hG
  have hpull : (G.comap e).CliqueFree n :=
    hG.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained
  obtain ⟨S, hS, htype⟩ := h (G.comap e) hpull
  obtain ⟨himage, himagetype⟩ := independent_image_of_comap e G hS
  exact ⟨e '' S, himage, himagetype.trans htype⟩

/-- The graph formulation depends only on the order type of its carrier. -/
theorem independent_property_iff_of_orderIso
    {V W : Type u} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder W] [WellFoundedLT W]
    (e : V ≃o W) {β : Ordinal.{u}} {n : ℕ} :
    (∀ G : SimpleGraph V, G.CliqueFree n →
      ∃ S : Set V, G.IsIndepSet S ∧ typeLT S = β) ↔
    (∀ G : SimpleGraph W, G.CliqueFree n →
      ∃ S : Set W, G.IsIndepSet S ∧ typeLT S = β) := by
  constructor
  · exact independent_property_of_orderEmbedding e.toOrderEmbedding
  · exact independent_property_of_orderEmbedding e.symm.toOrderEmbedding

/-- Work directly on any well-ordered carrier of the prescribed source type,
while retaining the exact registered Ramsey predicate. -/
theorem ordinalCardinalRamsey_nat_iff_on
    {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (α β : Ordinal.{u}) (n : ℕ) (hV : typeLT V = α) :
    OrdinalCardinalRamsey α β n ↔
      ∀ G : SimpleGraph V, G.CliqueFree n →
        ∃ S : Set V, G.IsIndepSet S ∧ typeLT S = β := by
  obtain ⟨r⟩ := Ordinal.type_eq.mp
    (show typeLT α.ToType = typeLT V by rw [Ordinal.type_toType, hV])
  let e : α.ToType ≃o V := OrderIso.ofRelIsoLT r
  exact (ordinalCardinalRamsey_nat_iff α β n).trans
    (independent_property_iff_of_orderIso e)

/-- Enlarging the source ordinal preserves a partition relation with fixed
targets. -/
theorem ordinalCardinalRamsey_nat_mono_source
    {α α' β : Ordinal.{u}} {n : ℕ} (hle : α ≤ α')
    (h : OrdinalCardinalRamsey α β n) : OrdinalCardinalRamsey α' β n := by
  obtain ⟨r⟩ := Ordinal.type_le_iff'.mp
    (show typeLT α.ToType ≤ typeLT α'.ToType by simpa only [Ordinal.type_toType] using hle)
  let e : α.ToType ↪o α'.ToType :=
    OrderEmbedding.ofStrictMono r (fun _ _ hxy => r.map_rel_iff.mpr hxy)
  rw [ordinalCardinalRamsey_nat_iff] at h ⊢
  exact independent_property_of_orderEmbedding e h

/-- Apply a partition relation inside a chosen suborder and return a subset
of the original carrier. -/
theorem independent_in_subset
    {V : Type u} [LinearOrder V] [WellFoundedLT V]
    {α β : Ordinal.{u}} {n : ℕ}
    (h : OrdinalCardinalRamsey α β n) (G : SimpleGraph V)
    (hG : G.CliqueFree n) (S : Set V) (hS : typeLT S = α) :
    ∃ T : Set V, T ⊆ S ∧ G.IsIndepSet T ∧ typeLT T = β := by
  let e : S ↪o V := OrderEmbedding.subtype (· ∈ S)
  have hpull : (G.comap e).CliqueFree n :=
    hG.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained
  obtain ⟨T, hT, htype⟩ :=
    (ordinalCardinalRamsey_nat_iff_on α β n hS).mp h (G.comap e) hpull
  obtain ⟨himage, himagetype⟩ := independent_image_of_comap e G hT
  refine ⟨e '' T, ?_, himage, himagetype.trans htype⟩
  rintro _ ⟨x, _, rfl⟩
  exact x.property

end W19OrdinalCoreNarrow
