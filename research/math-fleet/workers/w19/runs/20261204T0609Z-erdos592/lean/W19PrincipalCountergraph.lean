/- SPDX-License-Identifier: Apache-2.0
A necessary internal high-codegree condition on every countergraph in the
whole principal-exponent family of the registered ordinal Ramsey problem.
-/
import W19PrincipalCodegrees
namespace W19PrincipalCountergraph
open Ordinal Set
noncomputable section

theorem local_ranks {V : Type} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{0}} (nonzero : γ≠0) (hV : typeLT V=ω^(ω^γ))
    (G : SimpleGraph V) (S : Set V) (full : typeLT S=typeLT V)
    (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V)
    (θ : Ordinal.{0}) (low : θ<typeLT V) :
    ∃ a∈S, ∃ b∈S, a≠b ∧ θ<typeLT (S ∩ G.commonNeighbors a b : Set V) := by
  by_contra! bound
  obtain ⟨j⟩ := type_le_iff'.mp full.ge
  let into : V ↪o S := OrderEmbedding.ofStrictMono j (fun _ _ h => j.map_rel_iff.mpr h)
  let e : V ↪o V := into.trans (OrderEmbedding.subtype (·∈S))
  have cap (v w : V) (ne : v≠w) : typeLT ((G.comap e).commonNeighbors v w)≤θ := by
    let f (x : (G.comap e).commonNeighbors v w) : (S∩G.commonNeighbors (e v) (e w) : Set V) :=
      ⟨e x.val,(into x.val).property,x.property⟩
    exact (W19NeighborhoodPruning.monoBound f (fun _ _ h => e.strictMono h)).trans
      (bound _ (into v).property _ (into w).property (fun eq => ne (e.injective eq)))
  obtain ⟨I,ind,ord⟩ := W19PrincipalCodegrees.independent nonzero hV low (G.comap e) cap
  obtain ⟨image,imageOrd⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e G ind
  exact no (e '' I) (fun _ ⟨v,_,eq⟩ => eq ▸ (into v).property) image (imageOrd.trans ord)

theorem failure_iff {α γ : Ordinal.{0}} [Countable α.ToType] [Nonempty α.ToType]
    (nonzero : γ≠0) (shape : α=ω^(ω^γ)) :
    ¬OrdinalCardinalRamsey α α 3 ↔
      ∃ G : SimpleGraph α.ToType, G.CliqueFree 3 ∧ (∀ I : Set α.ToType,G.IsIndepSet I → typeLT I≠α) ∧
        ∀ S : Set α.ToType,typeLT S=α → ∀ θ<α,∃ a∈S,∃ b∈S,
          a≠b ∧ θ<typeLT (S∩G.commonNeighbors a b : Set α.ToType) := by
  have form : OrdinalCardinalRamsey α α 3 ↔ ∀ G : SimpleGraph α.ToType,G.CliqueFree 3 →
      ∃ I : Set α.ToType,G.IsIndepSet I ∧ typeLT I=α := by
    simpa using W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff α α 3
  rw [form]
  constructor
  · intro no
    obtain ⟨G,h⟩ := Classical.not_forall.mp no
    obtain ⟨free,missing⟩ := Classical.not_imp.mp h
    have absent (I : Set α.ToType) (ind : G.IsIndepSet I) : typeLT I≠α :=
      fun eq => missing ⟨I,ind,eq⟩
    refine ⟨G,free,absent,?_⟩
    intro S full θ low
    exact local_ranks nonzero ((type_toType α).trans shape) G S (full.trans (type_toType α).symm)
      (fun I _ ind eq => absent I ind (eq.trans (type_toType α))) θ (low.trans_eq (type_toType α).symm)
  · rintro ⟨G,free,no,_⟩ yes
    obtain ⟨I,ind,eq⟩ := yes G free
    exact no I ind eq
end
end W19PrincipalCountergraph
