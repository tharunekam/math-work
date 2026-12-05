/- SPDX-License-Identifier: Apache-2.0 -/
import W19PrivateFans

namespace W19SubdivisionStep
open Ordinal Set W19PrincipalResidual
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- Full endpoint reservoirs survive exclusion of an arbitrary finite family
of small sets, not necessarily neighborhoods. -/
theorem avoid_family {b : Ordinal.{u}} (hV : typeLT V = ω^b)
    (T : Set V) (full : typeLT T = typeLT V)
    (m : ℕ) (A : Fin m → Set V)
    (small : ∀ j, typeLT (A j) < typeLT V) :
    typeLT {y : V | y ∈ T ∧ ∀ j, y ∉ A j} = typeLT V := by
  classical
  let X := ((ω : Ordinal.{u}) ^ b).ToType
  have hX : typeLT X = ω^b := type_toType _
  obtain ⟨f⟩ := type_le_iff'.mp (hX.le.trans (hV.symm.le.trans full.symm.le))
  let e (x : X) : V := (f x).val
  have he : StrictMono e := fun _ _ h => f.map_rel_iff.mpr h
  obtain ⟨g,hg,ha⟩ := W19UniformRanks.avoidFinite e he hX A
    (fun j => (small j).trans_eq hV) Finset.univ
  let U := {y : V | y ∈ T ∧ ∀ j, y ∉ A j}
  let incl (x : X) : U := ⟨e (g x), (f (g x)).property,
    fun j => ha x j (Finset.mem_univ _)⟩
  exact le_antisymm (type_set_le _) (hV.le.trans
    (hX.ge.trans (W19NeighborhoodPruning.monoBound incl (fun _ _ h => he (hg h)))))

/-- Extend a finite induced configuration by a new branch vertex and
one private bridge to each selected old vertex. The other old vertices
need not be branch vertices. The new endpoint may be drawn from any
full subset of the localized region. -/
theorem full_extensions {a b : Ordinal.{u}} (hV : typeLT V = ω^b)
    (G : SimpleGraph V) (tri : G.CliqueFree 3) (R T D : Set V)
    (hT : T ⊆ R) (full : typeLT T = typeLT V)
    (hDa : typeLT D < ω^a) (hDb : typeLT D < typeLT V)
    (stop : ∀ B ⊆ R, G.IsIndepSet B → ω^a ≤ typeLT B →
      typeLT (residual G R B) < typeLT V)
    (m n : ℕ) (v : Fin m → V) (c : Fin n → Fin m)
    (hc : Function.Injective c)
    (smallN : ∀ j, typeLT (R ∩ G.neighborSet (v j) : Set V) < typeLT V)
    (mass : ∀ i, ω^a ≤ typeLT (R ∩ G.neighborSet (v (c i)) : Set V))
    (small : ∀ i j, j ≠ c i →
      typeLT ((R ∩ G.neighborSet (v (c i))) ∩ G.neighborSet (v j) : Set V) < ω^a) :
    typeLT {y : V | y ∈ T ∧ y ∉ D ∧ (∀ j, ¬G.Adj (v j) y) ∧
      ∃ x : Fin n → V, Function.Injective x ∧
      ∀ i, x i ∈ R ∧ x i ∉ D ∧ G.Adj (v (c i)) (x i) ∧ G.Adj (x i) y ∧
        ∀ j, j ≠ c i → ¬G.Adj (v j) (x i)} = typeLT V := by
  classical
  let A (j : Fin m) := R ∩ G.neighborSet (v j)
  let T₀ := T \ D
  have hT₀ : typeLT T₀ = typeLT V :=
    (W19NeighborhoodPruning.delete_small hV T (full.trans hV) D
      (hDb.trans_eq hV)).trans hV.symm
  let T₁ := {y : V | y ∈ T₀ ∧ ∀ j, y ∉ A j}
  have hT₁ : typeLT T₁ = typeLT V := avoid_family hV T₀ hT₀ m A smallN
  have blocks (i : Fin n) : ∃ B ⊆ R, B ⊆ G.neighborSet (v (c i)) ∧
      ω^a ≤ typeLT B ∧ ∀ x ∈ B, x ∉ D ∧ ∀ j, j ≠ c i → ¬G.Adj (v j) x := by
    obtain ⟨B,hBR,hBN,hB,havoid⟩ := W19PrivateFans.private_block G R (v (c i))
      (fun j : {j : Fin m // j ≠ c i} => v j.val) D (mass i)
      (fun j => small i j.val j.property) hDa
    exact ⟨B,hBR,hBN,hB,fun x hx => ⟨(havoid x hx).1,
      fun j hj => (havoid x hx).2 ⟨j,hj⟩⟩⟩
  choose B hBR hBN hB havoid using blocks
  have disj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact (havoid j x hj).2 (c i) (fun e => hij (hc e)) (hBN i hi)
  let L : List (Set V) := List.ofFn B
  have hs (C : Set V) (hC : C ∈ L) : typeLT (residual G R C) < typeLT V := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hC
    exact stop _ (hBR i)
      (fun _ hx _ hy hne => G.isIndepSet_neighborSet_of_triangleFree tri (v (c i))
        (hBN i hx) (hBN i hy) hne) (hB i)
  have hf := W19CommonBlockHits.hit_full hV G R L hs T₁ hT₁
  let U := {y : V | y ∈ T ∧ y ∉ D ∧ (∀ j, ¬G.Adj (v j) y) ∧
      ∃ x : Fin n → V, Function.Injective x ∧
      ∀ i, x i ∈ R ∧ x i ∉ D ∧ G.Adj (v (c i)) (x i) ∧ G.Adj (x i) y ∧
        ∀ j, j ≠ c i → ¬G.Adj (v j) (x i)}
  have sub : W19CommonBlockHits.hit G R L T₁ ⊆ U := by
    intro y hy
    obtain ⟨hyT,hyH⟩ := (W19CommonBlockHits.mem_hit G R L T₁ y).mp hy
    have hyR : y ∈ R := hT hyT.1.1
    have hits (i : Fin n) : ∃ x ∈ B i, G.Adj x y := by
      by_contra! bad
      exact hyH (B i) (List.mem_ofFn.mpr ⟨i,rfl⟩) ⟨hyR,bad⟩
    obtain ⟨x,hx,good⟩ := W19CommonBlockHits.distinct_witnesses G B disj y hits
    refine ⟨hyT.1.1,hyT.1.2,fun j h => hyT.2 j ⟨hyR,h⟩,x,hx,?_⟩
    intro i
    exact ⟨hBR i (good i).1,(havoid i (x i) (good i).1).1,
      hBN i (good i).1,(good i).2,(havoid i (x i) (good i).1).2⟩
  let incl (x : W19CommonBlockHits.hit G R L T₁) : U := ⟨x.val,sub x.property⟩
  exact le_antisymm (type_set_le _) (hf.ge.trans
    (W19NeighborhoodPruning.monoBound incl (fun _ _ h => h)))

end W19SubdivisionStep
