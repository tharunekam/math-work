/- SPDX-License-Identifier: Apache-2.0 -/
import W19LadderRangeOrder
import W19CountableLevelInterface
import W19OrdinalCoreNarrow

namespace W19HereditaryOrderedLadder
open Ordinal Set W19InducedHalfGraph W19SeparatedOrdinalLadder
universe u
noncomputable section

def Witness {V : Type u} [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ e : ladder ↪g G, Set.range e⊆S ∧ Ordered e ∧ typeLT (Set.range e)=ω+ω

/-- The containing order may be larger than the target and may live in any universe.
Only the induced subgraph on the prescribed set needs to be triangle-free. -/
theorem alternative {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (δ : Ordinal.{u}) (count : δ.card≤Cardinal.aleph0) (G : SimpleGraph V)
    (S : Set V) (free : (G.induce S).CliqueFree 3) (room : ω^δ≤typeLT S) :
    (∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^δ) ∨ Witness G S := by
  classical
  obtain ⟨d,eq⟩ := Ordinal.mem_range_lift_of_card_le.{0,u}
    (a:=Cardinal.aleph0) (b:=δ) (by simpa using count)
  have dc : d.card≤Cardinal.aleph0 := by
    apply Cardinal.lift_le.{u,0}.mp
    simpa only [Ordinal.lift_card,eq,Cardinal.lift_aleph0] using count
  let D := ((ω : Ordinal.{0})^d).ToType
  have lifted : Ordinal.lift.{u} (ω^d)=ω^δ := by
    rw [W19CountableLevelInterface.lift_omega_opow,eq]
  have room' : Ordinal.lift.{u} (typeLT D)≤Ordinal.lift.{0} (typeLT S) := by
    rw [Ordinal.lift_uzero,show typeLT D=ω^d from Ordinal.type_toType _,lifted]
    exact room
  obtain ⟨q⟩ := Ordinal.lift_type_le.{0,u,0}.mp room'
  let kS : D ↪o S := OrderEmbedding.ofStrictMono q (fun _ _ h=>q.map_rel_iff.mpr h)
  let k : D ↪o V := kS.trans (OrderEmbedding.subtype (·∈S))
  let H := G.comap k
  have hf : H.CliqueFree 3 := free.comap (SimpleGraph.Embedding.comap kS.toEmbedding (G.induce S)).isContained
  by_cases has : ∃ J : Set D,H.IsIndepSet J ∧ typeLT J=ω^d
  · obtain ⟨J,hj,order⟩ := has
    have imageOrd : Ordinal.lift.{u} (typeLT J)=typeLT (k '' J) := by
      simpa only [Ordinal.lift_uzero] using
        (k.strictMono.strictMonoOn J).orderIso.toRelIsoLT.ordinal_lift_type_eq
    refine Or.inl ⟨k '' J,?_,?_,imageOrd.symm.trans ((congrArg Ordinal.lift.{u} order).trans lifted)⟩
    · rintro _ ⟨v,_,rfl⟩
      exact (kS v).property
    · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj',rfl⟩ ne
      exact hj hi hj' (fun eq=>ne (congrArg k eq))
  · obtain ⟨e,left,right,sep⟩ := W19SeparatedOrdinalLadder.ordinal d dc H hf has
    let w : ladder ↪g G := (SimpleGraph.Embedding.comap k.toEmbedding G).comp e
    have loc : Set.range w⊆S := by
      rintro _ ⟨v,rfl⟩
      exact (kS (e v)).property
    have ordered : Ordered w := by
      refine ⟨k.strictMono.comp left,k.strictMono.comp right,?_⟩
      rcases sep with yes|yes
      · exact Or.inl (fun i j=>k.strictMono (yes i j))
      · exact Or.inr (fun i j=>k.strictMono (yes i j))
    exact Or.inr ⟨w,loc,ordered,W19LadderRangeOrder.range_type w ordered⟩

/-- The original ordinal statement strengthened by a same-graph hereditary ordered obstruction. -/
theorem failure_iff (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) :
    let α := (ω : Ordinal.{u})^δ
    ¬OrdinalCardinalRamsey α α 3 ↔ ∃ G : SimpleGraph α.ToType,G.CliqueFree 3 ∧
      (∀ I : Set α.ToType,G.IsIndepSet I → typeLT I≠α) ∧
      ∀ S : Set α.ToType,typeLT S=α → Witness G S := by
  let α := (ω : Ordinal.{u})^δ
  change ¬OrdinalCardinalRamsey α α 3 ↔ _
  have original : OrdinalCardinalRamsey α α 3 ↔ ∀ G : SimpleGraph α.ToType,G.CliqueFree 3 →
      ∃ I : Set α.ToType,G.IsIndepSet I ∧ typeLT I=α := by
    simpa using W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff α α 3
  rw [original]
  constructor
  · intro fail
    obtain ⟨G,h⟩ := Classical.not_forall.mp fail
    obtain ⟨free,no⟩ := Classical.not_imp.mp h
    have absent (I : Set α.ToType) (ind : G.IsIndepSet I) : typeLT I≠α := fun eq=>no ⟨I,ind,eq⟩
    refine ⟨G,free,absent,fun S full=>?_⟩
    exact (alternative δ hc G S (free.comap (SimpleGraph.Embedding.induce S).isContained) full.ge).resolve_left
      (fun ⟨I,_,ind,eq⟩=>absent I ind eq)
  · rintro ⟨G,free,no,_⟩ all
    obtain ⟨I,ind,eq⟩ := all G free
    exact no I ind eq

/-- A countergraph is characterized by hereditary ordered ladders alone: their first
cross edge already rules out an independent full suborder. -/
theorem ordered_iff (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) :
    let α := (ω : Ordinal.{u})^δ
    ¬OrdinalCardinalRamsey α α 3 ↔ ∃ G : SimpleGraph α.ToType,G.CliqueFree 3 ∧
      ∀ S : Set α.ToType,typeLT S=α → Witness G S := by
  refine Iff.trans (failure_iff δ hc) ?_
  constructor
  · rintro ⟨G,free,_,every⟩
    exact ⟨G,free,every⟩
  · rintro ⟨G,free,every⟩
    refine ⟨G,free,?_,every⟩
    intro I independent full
    obtain ⟨e,inside,_⟩ := every I full
    have adj : G.Adj (e (.inl 0)) (e (.inr 0)) :=
      e.map_rel_iff.mpr (show ladder.Adj (.inl 0) (.inr 0) from Nat.le_refl 0)
    exact independent (inside ⟨.inl 0,rfl⟩) (inside ⟨.inr 0,rfl⟩) adj.ne adj

end
end W19HereditaryOrderedLadder
