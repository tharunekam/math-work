/- SPDX-License-Identifier: Apache-2.0 -/
import W19CommonBlockHits

namespace W19PrivateFans
open Ordinal Set W19PrincipalResidual
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- A high-rank neighborhood has a private block against finitely many
centers whose intersections with it are small. A separate small forbidden
set can also be excluded. -/
theorem private_block {a : Ordinal.{u}} (G : SimpleGraph V) (R : Set V)
    (v : V) {ι : Type*} [Fintype ι] (z : ι → V) (D : Set V)
    (mass : ω^a ≤ typeLT (R ∩ G.neighborSet v : Set V))
    (small : ∀ i, typeLT ((R ∩ G.neighborSet v) ∩ G.neighborSet (z i) : Set V) < ω^a)
    (hD : typeLT D < ω^a) :
    ∃ B ⊆ R, B ⊆ G.neighborSet v ∧ ω^a ≤ typeLT B ∧
      ∀ x ∈ B, x ∉ D ∧ ∀ i, ¬G.Adj (z i) x := by
  classical
  let X := ((ω : Ordinal.{u}) ^ a).ToType
  have hX : typeLT X = ω^a := type_toType _
  obtain ⟨f⟩ := type_le_iff'.mp (hX.le.trans mass)
  let e (x : X) : V := (f x).val
  have he : StrictMono e := fun _ _ h => f.map_rel_iff.mpr h
  let A (i : ι) : Set V := (R ∩ G.neighborSet v) ∩ G.neighborSet (z i)
  obtain ⟨g,hg,havoid⟩ := W19UniformRanks.avoidFinite e he hX A small Finset.univ
  obtain ⟨k,hk,havoidD⟩ := W19UniformRanks.avoidFinite (e ∘ g)
    (he.comp hg) hX (fun _ : Unit => D) (fun _ => hD) Finset.univ
  let q := e ∘ g ∘ k
  have hq : StrictMono q := he.comp (hg.comp hk)
  let B := Set.range q
  refine ⟨B,?_,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (f (g (k x))).property.1
  · rintro _ ⟨x,rfl⟩
    exact (f (g (k x))).property.2
  · let incl (x : X) : B := ⟨q x,⟨x,rfl⟩⟩
    exact hX.ge.trans (W19NeighborhoodPruning.monoBound incl (fun _ _ h => hq h))
  · rintro _ ⟨x,rfl⟩
    refine ⟨havoidD x () (Finset.mem_univ _),fun i h => ?_⟩
    exact havoid (k x) i (Finset.mem_univ _) ⟨(f (g (k x))).property,h⟩

/-- For a localized countergraph, pairwise small codegree at the chosen
centers forces a full set of endpoints with a separate private neighbor
for each center. Each private neighbor misses all other chosen centers. -/
theorem full_private_fans {a b : Ordinal.{u}} (hV : typeLT V = ω^b)
    (G : SimpleGraph V) (tri : G.CliqueFree 3) (R T D : Set V)
    (hT : T ⊆ R) (full : typeLT T = typeLT V)
    (hD : typeLT D < ω^a)
    (stop : ∀ B ⊆ R, G.IsIndepSet B → ω^a ≤ typeLT B →
      typeLT (residual G R B) < typeLT V)
    (n : ℕ) (v : Fin n → V)
    (mass : ∀ i, ω^a ≤ typeLT (R ∩ G.neighborSet (v i) : Set V))
    (small : ∀ i j, i ≠ j →
      typeLT ((R ∩ G.neighborSet (v i)) ∩ G.neighborSet (v j) : Set V) < ω^a) :
    typeLT {y : V | y ∈ T ∧ ∃ x : Fin n → V, Function.Injective x ∧
      ∀ i, x i ∈ R ∧ x i ∉ D ∧ G.Adj (v i) (x i) ∧ G.Adj (x i) y ∧
        ∀ j, j ≠ i → ¬G.Adj (v j) (x i)} = typeLT V := by
  classical
  have blocks (i : Fin n) : ∃ B ⊆ R, B ⊆ G.neighborSet (v i) ∧ ω^a ≤ typeLT B ∧
      ∀ x ∈ B, x ∉ D ∧ ∀ j, j ≠ i → ¬G.Adj (v j) x := by
    obtain ⟨B,hBR,hBN,hB,havoid⟩ := private_block G R (v i)
      (fun j : {j : Fin n // j ≠ i} => v j.val) D (mass i)
      (fun j => small i j.val (Ne.symm j.property)) hD
    exact ⟨B,hBR,hBN,hB,fun x hx => ⟨(havoid x hx).1,
      fun j hj => (havoid x hx).2 ⟨j,hj⟩⟩⟩
  choose B hBR hBN hB havoid using blocks
  have disj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact (havoid j x hj).2 i hij (hBN i hi)
  let L : List (Set V) := List.ofFn B
  have hs (C : Set V) (hc : C ∈ L) : typeLT (residual G R C) < typeLT V := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact stop _ (hBR i)
      (fun _ hx _ hy hne => G.isIndepSet_neighborSet_of_triangleFree tri (v i)
        (hBN i hx) (hBN i hy) hne) (hB i)
  have hf := W19CommonBlockHits.hit_full hV G R L hs T full
  let U := {y : V | y ∈ T ∧ ∃ x : Fin n → V, Function.Injective x ∧
      ∀ i, x i ∈ R ∧ x i ∉ D ∧ G.Adj (v i) (x i) ∧ G.Adj (x i) y ∧
        ∀ j, j ≠ i → ¬G.Adj (v j) (x i)}
  have sub : W19CommonBlockHits.hit G R L T ⊆ U := by
    intro y hy
    obtain ⟨hyT,hyH⟩ := (W19CommonBlockHits.mem_hit G R L T y).mp hy
    have hits (i : Fin n) : ∃ x ∈ B i, G.Adj x y := by
      by_contra! bad
      exact hyH (B i) (List.mem_ofFn.mpr ⟨i,rfl⟩) ⟨hT hyT,bad⟩
    obtain ⟨x,hx,good⟩ := W19CommonBlockHits.distinct_witnesses G B disj y hits
    exact ⟨hyT,x,hx,fun i => ⟨hBR i (good i).1,(havoid i (x i) (good i).1).1,
      hBN i (good i).1,(good i).2,(havoid i (x i) (good i).1).2⟩⟩
  let incl (x : W19CommonBlockHits.hit G R L T) : U := ⟨x.val,sub x.property⟩
  exact le_antisymm (type_set_le _) (hf.ge.trans
    (W19NeighborhoodPruning.monoBound incl (fun _ _ h => h)))

end W19PrivateFans
