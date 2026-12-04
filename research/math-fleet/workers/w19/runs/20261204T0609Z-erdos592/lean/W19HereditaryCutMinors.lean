/- SPDX-License-Identifier: Apache-2.0
The same unrestricted Ramsey predicate admits a hereditary cut-matrix
criterion. A locally bounded cut rank over a nontrivial coefficient ring
on a well-order suffices for a full independent countable omega power.
-/
import W19CutMinors
import W19HereditaryOrderedLadder
namespace W19HereditaryCutMinors
open Ordinal Set W19CutMinors
universe u v
open scoped Classical
noncomputable section
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

def boundedAt (R : Type v) [CommRing R] (G : SimpleGraph V) (c : V) : Prop :=
  ∃ N : ℕ,∀ n>N,∀ rows cols : Fin n → V,(∀ i,rows i<c) → (∀ i,c≤cols i) →
    (Matrix.det (fun i j=>if G.Adj (rows i) (cols j) then (1:R) else 0))=0

theorem alternative (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) (G : SimpleGraph V)
    (free : G.CliqueFree 3) (room : ω^δ≤typeLT V) :
    (∃ I : Set V,G.IsIndepSet I ∧ typeLT I=ω^δ) ∨ (∃ c a b,certificate.{u,v} G c a b) := by
  let S : Set V := univ
  have eq : typeLT S=typeLT V := (OrderIso.Set.univ (α:=V)).ordinalType_congr
  rcases W19HereditaryOrderedLadder.alternative δ hc G S
    (free.comap (SimpleGraph.Embedding.induce S).isContained) (room.trans eq.ge) with win|hit
  · obtain ⟨I,_,ind,order⟩ := win
    exact Or.inl ⟨I,ind,order⟩
  · obtain ⟨e,_,ordered,_⟩ := hit
    exact Or.inr (minors G e ordered)

theorem bounded (R : Type v) [CommRing R] [Nontrivial R] (δ : Ordinal.{u})
    (hc : δ.card≤Cardinal.aleph0) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (room : ω^δ≤typeLT V) (finite : ∀ c,boundedAt R G c) :
    ∃ I : Set V,G.IsIndepSet I ∧ typeLT I=ω^δ := by
  rcases alternative.{u,v} δ hc G free room with win|⟨c,a,b,_,_,left,right,det⟩
  · exact win
  obtain ⟨N,zero⟩ := finite c
  have z := zero (N+1) (Nat.lt_succ_self _) (fun i=>a i) (fun i=>b i)
    (fun i=>left i) (fun i=>right i)
  exact (one_ne_zero ((det R (N+1)).symm.trans z)).elim

theorem failure_iff (δ : Ordinal.{u}) (hc : δ.card≤Cardinal.aleph0) :
    let α := (ω : Ordinal.{u})^δ
    ¬OrdinalCardinalRamsey α α 3 ↔ ∃ G : SimpleGraph α.ToType,G.CliqueFree 3 ∧
      ∀ S : Set α.ToType,typeLT S=α → ∃ c a b, certificate.{u,0} (G.induce S) c a b := by
  let α := (ω : Ordinal.{u})^δ
  change ¬OrdinalCardinalRamsey α α 3 ↔ _
  rw [W19OrdinalCoreNarrow.ordinalCardinalRamsey_triangle_iff]
  constructor
  · intro fail
    obtain ⟨G,miss⟩ := Classical.not_forall.mp fail
    obtain ⟨free,no⟩ := Classical.not_imp.mp miss
    refine ⟨G,free,fun S full=>?_⟩
    rcases alternative δ hc (G.induce S) (free.comap (SimpleGraph.Embedding.induce S).isContained)
      full.ge with ⟨I,ind,order⟩|found
    · let e : S ↪o α.ToType := OrderEmbedding.subtype (·∈S)
      obtain ⟨mapped,size⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e G ind
      exact (no ⟨e '' I,mapped,size.trans order⟩).elim
    · exact found
  · rintro ⟨G,free,all⟩ win
    obtain ⟨I,ind,full⟩ := win G free
    obtain ⟨c,a,b,_,_,left,right,det⟩ := all I full
    have eq := det ℤ 1
    have noedge (i j : Fin 1) : ¬(G.induce I).Adj (a i) (b j) :=
      fun h=>ind (a i).property (b j).property (fun eq=>h.ne (Subtype.ext eq)) h
    rw [Matrix.det_fin_one] at eq
    change (if (G.induce I).Adj (a 0) (b 0) then (1:ℤ) else 0)=1 at eq
    simp at eq
    exact noedge 0 0 eq
end
end W19HereditaryCutMinors
