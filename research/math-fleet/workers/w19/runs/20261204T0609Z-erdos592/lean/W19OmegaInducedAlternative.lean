/- SPDX-License-Identifier: Apache-2.0 -/
import W19InducedSubdivision

/-! On the ordinal ω^(ω^ω), a triangle-free graph has a full independent
set or one of two explicit induced countably infinite configurations. -/
namespace W19OmegaInducedAlternative
open Ordinal Set SimpleGraph W19OmegaRows W19CliqueSubdivision
open scoped SimpleGraph

/-- Infinite codegree in a triangle-free graph gives an induced K_{2,ω}. -/
theorem bipartite_of_codegree {V : Type*} (g : SimpleGraph V) (tri : g.CliqueFree 3)
    {v w : V} (ne : v ≠ w) (inf : (g.commonNeighbors v w).Infinite) :
    completeBipartiteGraph (Fin 2) ℕ ⊴ g := by
  let b : Fin 2 → V
    | 0 => v
    | 1 => w
  let s := inf.natEmbedding _
  let m (i : ℕ) := (s i).val
  have edge (i : Fin 2) (n : ℕ) : g.Adj (b i) (m n) := by
    fin_cases i
    · exact (g.mem_commonNeighbors.mp (s n).property).1
    · exact (g.mem_commonNeighbors.mp (s n).property).2
  have left (i j : Fin 2) : ¬g.Adj (b i) (b j) :=
    fun adj => g.isIndepSet_neighborSet_of_triangleFree tri (m 0)
      (edge i 0).symm (edge j 0).symm adj.ne adj
  have rightSide (i j : ℕ) : ¬g.Adj (m i) (m j) :=
    fun adj => g.isIndepSet_neighborSet_of_triangleFree tri (b 0)
      (edge 0 i) (edge 0 j) adj.ne adj
  have injB : Function.Injective b := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim
  let f : Fin 2 ⊕ ℕ → V := Sum.elim b m
  have inj : Function.Injective f := by
    intro x y eq
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (injB eq)
      | inr n => exact ((edge i n).ne eq).elim
    | inr n =>
      cases y with
      | inl j => exact ((edge j n).ne eq.symm).elim
      | inr k => exact congrArg Sum.inr (s.injective (Subtype.ext eq))
  have adj (x y) : g.Adj (f x) (f y) ↔ (completeBipartiteGraph (Fin 2) ℕ).Adj x y := by
    cases x with
    | inl i =>
      cases y with
      | inl j => exact iff_of_false (left i j) (by simp [completeBipartiteGraph_adj])
      | inr n => exact iff_of_true (edge i n) (by simp [completeBipartiteGraph_adj])
    | inr n =>
      cases y with
      | inl j => exact iff_of_true (edge j n).symm (by simp [completeBipartiteGraph_adj])
      | inr k => exact iff_of_false (rightSide n k) (by simp [completeBipartiteGraph_adj])
  exact ⟨⟨⟨f,inj⟩,adj _ _⟩⟩

theorem on_carrier (g : SimpleGraph Carrier) (tri : g.CliqueFree 3) :
    (∃ I : Set Carrier, g.IsIndepSet I ∧ typeLT I = target) ∨
    completeBipartiteGraph (Fin 2) ℕ ⊴ g ∨ subdivision ⊴ g := by
  classical
  by_cases yes : ∃ I : Set Carrier, g.IsIndepSet I ∧ typeLT I = target
  · exact Or.inl yes
  push Not at yes
  by_cases fin : W19ProtectedFans.FiniteCodegrees g
  · have hU : typeLT (univ : Set Carrier) = target :=
      (OrderIso.Set.univ (α := Carrier)).ordinalType_congr.trans carrier_type
    obtain ⟨f,_,_⟩ := W19InducedSubdivision.inside g tri fin yes _ hU
    exact Or.inr (Or.inr ⟨f⟩)
  · unfold W19ProtectedFans.FiniteCodegrees at fin
    push Not at fin
    obtain ⟨v,w,ne,inf⟩ := fin
    exact Or.inr (Or.inl (bipartite_of_codegree g tri ne inf))

/-- The local graph obstructions transfer to the exact canonical ordinal
carrier and, more generally, every well-order of at least this type. -/
theorem alternative {V : Type} [LinearOrder V] [WellFoundedLT V]
    (room : target ≤ typeLT V) (g : SimpleGraph V) (tri : g.CliqueFree 3) :
    (∃ I : Set V, g.IsIndepSet I ∧ typeLT I = target) ∨
    completeBipartiteGraph (Fin 2) ℕ ⊴ g ∨ subdivision ⊴ g := by
  obtain ⟨f⟩ := type_le_iff'.mp (carrier_type.le.trans room)
  let e : Carrier ↪o V := OrderEmbedding.ofStrictMono f (fun _ _ h => f.map_rel_iff.mpr h)
  let embed := SimpleGraph.Embedding.comap e.toEmbedding g
  rcases on_carrier (g.comap e) (tri.comap embed.isContained) with ⟨I,hi,ht⟩|hb|hs
  · obtain ⟨im,typ⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g hi
    exact Or.inl ⟨e '' I,im,typ.trans ht⟩
  · exact Or.inr (Or.inl (hb.trans embed.isIndContained))
  · exact Or.inr (Or.inr (hs.trans embed.isIndContained))
end W19OmegaInducedAlternative
