/- SPDX-License-Identifier: Apache-2.0
Transport the countable-exponent stable ordinal theorem from the base
universe to prescribed suborders of arbitrary well-ordered graph carriers.
-/
import W19InducedHalfGraph
import W19CountableLevelInterface
namespace W19StableOrdinalTransfer
open Ordinal
universe u

abbrev Base := ∀ (d : Ordinal.{0}),d.card≤Cardinal.aleph0 →
  ∀ (G : SimpleGraph ((ω : Ordinal.{0})^d).ToType),G.CliqueFree 3 → ¬W19StableUltrafilter.Half G →
    ∃ I : Set ((ω : Ordinal.{0})^d).ToType,G.IsIndepSet I ∧ typeLT I=ω^d

/-- It is enough for the induced graph on S to be triangle-free. The
ambient order and S may have any cardinality and any larger order type. -/
theorem inSubsetOfFree (base : Base) {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) (G : SimpleGraph V) (S : Set V)
    (free : (G.induce S).CliqueFree 3) (room : ω^δ≤typeLT S) :
    (∃ I : Set V,I⊆S ∧ G.IsIndepSet I ∧ typeLT I=ω^δ) ∨
      Nonempty (W19InducedHalfGraph.ladder ↪g G.induce S) := by
  classical
  by_cases hit : W19StableUltrafilter.Half (G.induce S)
  · exact Or.inr (W19InducedHalfGraph.induced _ free hit)
  left
  obtain ⟨d,eq⟩ := Ordinal.mem_range_lift_of_card_le.{0,u}
    (a:=Cardinal.aleph0) (b:=δ) (by simpa using hc)
  have count : d.card≤Cardinal.aleph0 := by
    apply Cardinal.lift_le.{u,0}.mp
    simpa only [Ordinal.lift_card,eq,Cardinal.lift_aleph0] using hc
  let D := ((ω : Ordinal.{0})^d).ToType
  have lifted : Ordinal.lift.{u} (ω^d)=ω^δ := by
    rw [W19CountableLevelInterface.lift_omega_opow,eq]
  have bound : Ordinal.lift.{u} (typeLT D)≤Ordinal.lift.{0} (typeLT S) := by
    rw [Ordinal.lift_uzero,show typeLT D=ω^d from Ordinal.type_toType _,lifted]
    exact room
  obtain ⟨q⟩ := Ordinal.lift_type_le.{0,u,0}.mp bound
  let eS : D ↪o S := OrderEmbedding.ofStrictMono q (fun _ _ le => q.map_rel_iff.mpr le)
  let e : D ↪o V := eS.trans (OrderEmbedding.subtype (·∈S))
  let H := G.comap e
  have freeH : H.CliqueFree 3 :=
    free.comap (SimpleGraph.Embedding.comap eS.toEmbedding (G.induce S)).isContained
  have noH : ¬ W19StableUltrafilter.Half H := by
    rintro ⟨a,b,cross⟩
    exact hit ⟨fun i => eS (a i),fun j => eS (b j),cross⟩
  obtain ⟨I,ind,full⟩ := base d count H freeH noH
  have imageType : Ordinal.lift.{u} (typeLT I)=typeLT (e '' I) := by
    simpa only [Ordinal.lift_uzero] using
      (e.strictMono.strictMonoOn I).orderIso.toRelIsoLT.ordinal_lift_type_eq
  refine ⟨e '' I,?_,?_,imageType.symm.trans ((congrArg Ordinal.lift.{u} full).trans lifted)⟩
  · rintro _ ⟨i,_,rfl⟩;exact (eS i).property
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ ne
    exact ind hi hj (fun h => ne (congrArg e h))

theorem inSubset (base : Base) {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (room : ω^δ≤typeLT S) :
    (∃ I : Set V,I⊆S ∧ G.IsIndepSet I ∧ typeLT I=ω^δ) ∨
      Nonempty (W19InducedHalfGraph.ladder ↪g G.induce S) :=
  inSubsetOfFree base δ hc G S (free.comap (SimpleGraph.Embedding.induce S).isContained) room
end W19StableOrdinalTransfer
