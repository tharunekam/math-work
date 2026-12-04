/- SPDX-License-Identifier: Apache-2.0
On any prescribed suborder large enough to contain a countable omega-power,
local triangle-freeness forces a full independent set or an induced infinite
half-graph. Failure of the registered ordinal Ramsey relation is equivalent
to a triangle-free witness with half-graphs in every full suborder.
-/
import W19StableOrdinalRamsey
import W19StableOrdinalTransfer
namespace W19Erdos592HalfGraph
open Ordinal W19InducedHalfGraph
universe u

theorem alternative {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) (G : SimpleGraph V) (S : Set V)
    (free : (G.induce S).CliqueFree 3) (room : ω^δ≤typeLT S) :
    (∃ I : Set V,I⊆S ∧ G.IsIndepSet I ∧ typeLT I=ω^δ) ∨ Nonempty (ladder ↪g G.induce S) :=
  W19StableOrdinalTransfer.inSubsetOfFree W19StableOrdinalRamsey.stable δ hc G S free room

private theorem noLadderOnIndependent {V : Type u} (G : SimpleGraph V) (I : Set V)
    (ind : G.IsIndepSet I) : ¬Nonempty (ladder ↪g G.induce I) := by
  rintro ⟨e⟩
  let a := e (Sum.inl 0)
  let b := e (Sum.inr 0)
  have edge : G.Adj a.val b.val :=
    e.map_rel_iff.mpr (show ladder.Adj (Sum.inl 0) (Sum.inr 0) from le_rfl)
  exact ind a.property b.property edge.ne edge

/-- Every triangle-free counterexample contains an induced half-graph in
every sufficiently large suborder, including all the exact-type copies. -/
theorem localCountergraph {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) (G : SimpleGraph V) (S : Set V)
    (free : (G.induce S).CliqueFree 3) :
    (¬∃ I : Set V,I⊆S ∧ G.IsIndepSet I ∧ typeLT I=ω^δ) ↔
      ∀ T : Set V,T⊆S → ω^δ≤typeLT T → Nonempty (ladder ↪g G.induce T) := by
  constructor
  · intro no T sub room
    have tf : (G.induce T).CliqueFree 3 :=
      free.comap (G.induceHomOfLE sub).isContained
    obtain ⟨I,hI,ind,size⟩|found := alternative δ hc G T tf room
    · exact (no ⟨I,hI.trans sub,ind,size⟩).elim
    · exact found
  · intro all
    rintro ⟨I,hI,ind,size⟩
    exact noLadderOnIndependent G I ind (all I hI size.ge)

/-- Specialization to the exact two-color ordinal partition relation in
Erdős 592, for every countable exponent and in its declared universe. -/
theorem failure_iff (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) :
    ¬OrdinalCardinalRamsey (ω^δ) (ω^δ) 3 ↔
      ∃ G : SimpleGraph (ω^δ).ToType,G.CliqueFree 3 ∧
        ∀ S : Set (ω^δ).ToType,typeLT S=ω^δ → Nonempty (ladder ↪g G.induce S) := by
  rw [W19OrdinalCoreNarrow.ordinalCardinalRamsey_triangle_iff]
  constructor
  · intro fail
    obtain ⟨G,miss⟩ := Classical.not_forall.mp fail
    obtain ⟨free,no⟩ := Classical.not_imp.mp miss
    refine ⟨G,free,?_⟩
    intro S full
    have sf : (G.induce S).CliqueFree 3 := free.comap (SimpleGraph.Embedding.induce S).isContained
    obtain ⟨I,_,ind,eq⟩|ladder := alternative δ hc G S sf full.ge
    · exact (no ⟨I,ind,eq⟩).elim
    · exact ladder
  · rintro ⟨G,free,all⟩ win
    obtain ⟨I,ind,eq⟩ := win G free
    exact noLadderOnIndependent G I ind (all I eq)
end W19Erdos592HalfGraph
