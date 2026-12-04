/- SPDX-License-Identifier: Apache-2.0
The countable ordinals with the full-order triangle-free Ramsey property
after excluding an induced infinite half-graph are precisely the additive
principal ordinals (including zero in Mathlib's convention).
-/
import W19Erdos592HalfGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace W19StableClassification
open Ordinal Set W19StableUltrafilter
universe u
noncomputable section

def Property (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType, G.CliqueFree 3 → ¬Half G →
    ∃ I : Set α.ToType,G.IsIndepSet I ∧ typeLT I=α

def cut {V : Type u} (c : V→Fin 2) : SimpleGraph V where
  Adj x y := c x ≠ c y
  symm := ⟨fun _ _ h=>Ne.symm h⟩
  loopless := ⟨fun _=>not_ne_iff.mpr rfl⟩

theorem cut_free {V : Type u} (c : V→Fin 2) : (cut c).CliqueFree 3 := by
  have col : (cut c).Colorable 2 := ⟨⟨c,fun h=>h⟩⟩
  exact col.cliqueFree (by decide)

theorem cut_no_half {V : Type u} (c : V→Fin 2) : ¬Half (cut c) := by
  rintro ⟨a,b,edges⟩
  have h00 : c (a 0) ≠ c (b 0) := (edges 0 0).2 le_rfl
  have h01 : c (a 0) ≠ c (b 1) := (edges 0 1).2 (by decide)
  have h11 : c (a 1) ≠ c (b 1) := (edges 1 1).2 le_rfl
  have h10 : c (a 1) = c (b 0) := by
    by_contra ne
    exact (by decide : ¬1≤(0 : ℕ)) ((edges 1 0).1 ne)
  omega

theorem necessary (α : Ordinal.{u}) (prop : Property α) : IsPrincipal (· + ·) α := by
  classical
  rw [isPrincipal_add_iff_add_self_lt]
  intro b hb
  by_contra! big
  let B := b.ToType
  let X := ULift.{u} (Fin 2) ×ₗ B
  have card2 : typeLT (ULift.{u} (Fin 2))=2 := by rw [type_fintype];simp
  have ht : typeLT X=b+b := by
    let e : ((· < ·) : X→X→Prop) ≃r Prod.Lex ((· < ·) : ULift.{u} (Fin 2)→_→Prop)
        ((· < ·) : B→_→Prop) := ⟨ofLex,Iff.rfl⟩
    rw [e.ordinalType_congr,type_prod_lex,card2,type_toType,Ordinal.mul_two]
  obtain ⟨q⟩ := type_le_iff'.mp ((type_toType α).le.trans (big.trans ht.ge))
  let f (x : α.ToType) : X := q x
  let c (x : α.ToType) : Fin 2 := (ofLex (f x)).1.down
  obtain ⟨I,ind,full⟩ := prop (cut c) (cut_free c) (cut_no_half c)
  let g (x : I) : B := (ofLex (f x.val)).2
  have asc : StrictMono g := by
    intro x y lt
    have eq : c x.val = c y.val := by
      by_contra ne
      exact ind x.property y.property (ne_of_lt lt : x.val ≠ y.val) ne
    have le : f x.val < f y.val := q.map_rel_iff.mpr lt
    rcases Prod.Lex.lt_iff.mp le with h|h
    · exact (ne_of_lt h (ULift.ext _ _ eq)).elim
    · exact h.2
  exact hb.not_ge (full.ge.trans ((W19NeighborhoodPruning.monoBound g asc).trans (type_toType b).le))

theorem classification (α : Ordinal.{u}) (hc : α.card≤Cardinal.aleph0) :
    Property α ↔ IsPrincipal (· + ·) α := by
  refine ⟨necessary α,?_⟩
  intro hp
  rcases isPrincipal_add_iff_zero_or_omega0_opow.mp hp with rfl|⟨δ,rfl⟩
  · intro G _ _
    exact ⟨∅,by simp,by simp⟩
  intro G free no
  have hδ := (card_le_card (right_le_opow δ one_lt_omega0)).trans hc
  let S : Set (ω^δ).ToType := Set.univ
  have room : ω^δ ≤ typeLT S := (type_toType _).ge.trans
    (W19NeighborhoodPruning.monoBound (fun x : (ω^δ).ToType=>(⟨x,Set.mem_univ _⟩ : S)) (fun _ _ h=>h))
  rcases W19StableOrdinalTransfer.inSubset W19StableOrdinalRamsey.stable δ hδ G free S room with win|emb
  · obtain ⟨I,_,hi,ht⟩ := win; exact ⟨I,hi,ht⟩
  · obtain ⟨a,b,adj⟩ := (W19InducedHalfGraph.half_iff _ (free.comap (SimpleGraph.Embedding.induce S).isContained)).mpr emb
    exact (no ⟨fun i=>(a i).val,fun i=>(b i).val,adj⟩).elim
end
end W19StableClassification
