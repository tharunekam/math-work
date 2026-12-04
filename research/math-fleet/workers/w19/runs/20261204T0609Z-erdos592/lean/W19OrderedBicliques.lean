/- SPDX-License-Identifier: Apache-2.0 -/
import W19FiniteCommonRanks

/-! Induced complete bipartite graphs with any fixed finite side and any
prescribed ordered side of proper type in a triangle-free countergraph. -/
namespace W19OrderedBicliques
open Ordinal Set W19OmegaRows W19FiniteGuardGrid
open scoped SimpleGraph

theorem alternative {V : Type} [LinearOrder V] [WellFoundedLT V]
    (g : SimpleGraph V) (triangleFree : g.CliqueFree 3) (S : Set V) (room : target ≤ typeLT S)
    (k : ℕ) (β : Ordinal.{0}) (small : β < target) :
    (∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = target) ∨
    ∃ f : completeBipartiteGraph (Fin k) β.ToType ↪g g,
      Set.range f ⊆ S ∧ StrictMono (fun x : β.ToType => f (Sum.inr x)) := by
  classical
  by_cases yes : ∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = target
  · exact Or.inl yes
  push Not at yes
  obtain ⟨c,hc,large⟩ := W19FiniteCommonRanks.cofinal_common (k+1) g S room yes β small
  let D := common g S c
  obtain ⟨e⟩ := type_le_iff'.mp (show typeLT β.ToType ≤ typeLT D from (type_toType _).le.trans large.le)
  let b (i : Fin k) := c i.castSucc
  let m (x : β.ToType) := (e x).val
  have bi : Function.Injective b := c.injective.comp (Fin.castSucc_injective k)
  have mi : StrictMono m := fun _ _ h => e.map_rel_iff.mpr h
  have edge (i : Fin k) (x : β.ToType) : g.Adj (b i) (m x) := (e x).property.2 i.castSucc
  have nonempty : Nonempty D := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (ne_of_gt (zero_le.trans_lt large))
  obtain ⟨w⟩ := nonempty
  have left (i j : Fin k) : ¬g.Adj (b i) (b j) := fun adj =>
    g.isIndepSet_neighborSet_of_triangleFree triangleFree w.val
      (w.property.2 i.castSucc).symm (w.property.2 j.castSucc).symm adj.ne adj
  have right (x y : β.ToType) : ¬g.Adj (m x) (m y) := fun adj =>
    g.isIndepSet_neighborSet_of_triangleFree triangleFree (c 0)
      ((e x).property.2 0) ((e y).property.2 0) adj.ne adj
  let f := Sum.elim b m
  have inject : Function.Injective f := by
    intro p q eq
    cases p with
    | inl i =>
      cases q with
      | inl j => exact congrArg Sum.inl (bi eq)
      | inr x => exact ((edge i x).ne eq).elim
    | inr x =>
      cases q with
      | inl i => exact ((edge i x).ne eq.symm).elim
      | inr y => exact congrArg Sum.inr (mi.injective eq)
  have adj (p q) : g.Adj (f p) (f q) ↔ (completeBipartiteGraph (Fin k) β.ToType).Adj p q := by
    cases p with
    | inl i =>
      cases q with
      | inl j => exact iff_of_false (left i j) (by simp [completeBipartiteGraph_adj])
      | inr x => exact iff_of_true (edge i x) (by simp [completeBipartiteGraph_adj])
    | inr x =>
      cases q with
      | inl i => exact iff_of_true (edge i x).symm (by simp [completeBipartiteGraph_adj])
      | inr y => exact iff_of_false (right x y) (by simp [completeBipartiteGraph_adj])
  let embed : completeBipartiteGraph (Fin k) β.ToType ↪g g := ⟨⟨f,inject⟩,adj _ _⟩
  refine Or.inr ⟨embed,?_,mi⟩
  rintro v ⟨p,rfl⟩
  cases p with
  | inl i => exact hc i.castSucc
  | inr x => exact (e x).property.1

/-- In particular, excluding a single such induced biclique establishes
the desired ordinal-size independent set. -/
theorem independent_of_excluded {V : Type} [LinearOrder V] [WellFoundedLT V]
    (g : SimpleGraph V) (triangleFree : g.CliqueFree 3) (S : Set V) (room : target ≤ typeLT S)
    (k : ℕ) (β : Ordinal.{0}) (small : β < target)
    (exclude : ¬ completeBipartiteGraph (Fin k) β.ToType ⊴ g) :
    ∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = target := by
  obtain yes|⟨f,_,_⟩ := alternative g triangleFree S room k β small
  · exact yes
  · exact (exclude ⟨f⟩).elim
end W19OrderedBicliques
