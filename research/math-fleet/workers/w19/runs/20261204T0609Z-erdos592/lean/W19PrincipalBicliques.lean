/- SPDX-License-Identifier: Apache-2.0
An internal ordered complete bipartite graph is compulsory for every fixed
finite left side and proper right-side order type in any true countergraph
on a countable double omega power. Use the exact registered Ramsey relation.
-/
import W19PrincipalCommonRanks
import W19OrdinalFrontier
namespace W19PrincipalBicliques
open Ordinal Set W19FiniteGuardGrid
open scoped SimpleGraph
noncomputable section

theorem embed {V : Type} [LinearOrder V] [WellFoundedLT V]
    (g : SimpleGraph V) (triangleFree : g.CliqueFree 3) (S : Set V)
    (k : ℕ) (β : Ordinal.{0}) (rich : Rich g S (k+1) β) :
    ∃ f : completeBipartiteGraph (Fin k) β.ToType ↪g g,
      Set.range f ⊆ S ∧ StrictMono (fun x : β.ToType => f (Sum.inr x)) := by
  classical
  obtain ⟨c,hc,large⟩ := rich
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
  refine ⟨embed,?_,mi⟩
  rintro v ⟨p,rfl⟩
  cases p with
  | inl i => exact hc i.castSucc
  | inr x => exact (e x).property.1

theorem failure_iff (γ : Ordinal.{0}) (hc : γ.card≤Cardinal.aleph0) (nonzero : γ≠0) :
    let α := (ω : Ordinal.{0})^(ω^γ)
    ¬OrdinalCardinalRamsey α α 3 ↔
      ∃ G : SimpleGraph α.ToType, G.CliqueFree 3 ∧ (∀ I : Set α.ToType,G.IsIndepSet I → typeLT I≠α) ∧
        ∀ S : Set α.ToType,typeLT S=α → ∀ (k : ℕ) (β : Ordinal.{0}),β<α →
          ∃ f : completeBipartiteGraph (Fin k) β.ToType ↪g G,Set.range f⊆S ∧
            StrictMono (fun x : β.ToType => f (Sum.inr x)) := by
  let α := (ω : Ordinal.{0})^(ω^γ)
  change ¬OrdinalCardinalRamsey α α 3 ↔ _
  have count : α.card≤Cardinal.aleph0 := (W19OrdinalFrontier.countable_omega_power_iff _).mpr
    ((W19OrdinalFrontier.countable_omega_power_iff _).mpr hc)
  have : Countable α.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using count)
  have : Nonempty α.ToType := (type_ne_zero_iff_nonempty (r := ((·<·) : α.ToType → α.ToType → Prop))).mp
    (by rw [type_toType]; exact opow_ne_zero _ omega0_ne_zero)
  have form : OrdinalCardinalRamsey α α 3 ↔ ∀ G : SimpleGraph α.ToType,G.CliqueFree 3 →
      ∃ I : Set α.ToType,G.IsIndepSet I ∧ typeLT I=α := by
    simpa using W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff α α 3
  rw [form]
  constructor
  · intro fail
    obtain ⟨G,m⟩ := Classical.not_forall.mp fail
    obtain ⟨free,no⟩ := Classical.not_imp.mp m
    have absent (I : Set α.ToType) (ind : G.IsIndepSet I) : typeLT I≠α := fun eq => no ⟨I,ind,eq⟩
    refine ⟨G,free,absent,?_⟩
    intro S full k β small
    have law : W19PrincipalGuardCenters.LawAt (typeLT α.ToType) (k+1) := W19PrincipalCommonRanks.all_arities (V := α.ToType) nonzero (type_toType α) (k+1)
    exact embed G free S k β (law G S ((type_toType α).le.trans_eq full.symm)
      (fun I _ ind eq => absent I ind (eq.trans (type_toType α))) β (small.trans_eq (type_toType α).symm))
  · rintro ⟨G,free,no,_⟩ yes
    obtain ⟨I,ind,eq⟩ := yes G free
    exact no I ind eq
end
end W19PrincipalBicliques
