/- SPDX-License-Identifier: Apache-2.0
Universe-polymorphic ordered induced bicliques in every full suborder of a
triangle-free countergraph. The larger ambient order need not be countable.
-/
import W19UniverseGuardRanks
import W19UniversalPentagonRamsey
namespace W19UniversalBicliques
open Ordinal Set W19UniverseGuardRanks
open scoped SimpleGraph
universe u
noncomputable section
theorem embed {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (g : SimpleGraph V) (triangleFree : g.CliqueFree 3) (S : Set V)
    (k : ℕ) (β : Ordinal.{u}) (rich : Rich g S (k+1) β) :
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

theorem alternative {V : Type u} [LinearOrder V] [WellFoundedLT V] (γ : Ordinal.{u})
    (count : γ.card≤Cardinal.aleph0) (nz : γ≠0) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (room : ω^(ω^γ)≤typeLT S) (k : ℕ) (δ : Ordinal.{u}) (small : δ<ω^(ω^γ)) :
    (∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^γ)) ∨
    ∃ f : completeBipartiteGraph (Fin k) δ.ToType ↪g G,
      Set.range f⊆S ∧ StrictMono (fun x : δ.ToType => f (Sum.inr x)) := by
  by_cases yes : ∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^γ)
  · exact Or.inl yes
  push Not at yes
  exact Or.inr (embed G free S k δ (countable_exponent γ count nz (k+1) G S room yes δ small))

theorem anchored (γ : Ordinal.{u}) (hc : γ.card≤Cardinal.aleph0) (nz : γ≠0)
    (G : SimpleGraph (ω^(ω^γ)).ToType) (free : G.CliqueFree 3) (S : Set (ω^(ω^γ)).ToType)
    (full : typeLT S=ω^(ω^γ)) (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠ω^(ω^γ)) :
    ∃ a∈S,∃ b∈S,G.Adj a b ∧ ∀ (k : ℕ) (δ : Ordinal.{u}),δ<ω^(ω^γ) →
      ∃ e : completeBipartiteGraph (Fin k) δ.ToType ↪g G,
        Set.range e⊆S ∧ StrictMono (fun x : δ.ToType => e (Sum.inr x)) ∧
        ∀ z,∃ f : (SimpleGraph.cycleGraph 5) ↪g G,
          f 0=a ∧ f 1=b ∧ f 3=e z ∧ Set.range f⊆S := by
  classical
  let α := (ω : Ordinal.{u})^(ω^γ)
  have c : α.card≤Cardinal.aleph0 := (W19OrdinalFrontier.countable_omega_power_iff _).mpr
    ((W19OrdinalFrontier.countable_omega_power_iff _).mpr hc)
  have : Countable α.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using c)
  have : Nonempty α.ToType := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [type_toType]; exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨W,ws,hw,all⟩ := W19PrincipalPentagons.centers nz (type_toType α) G free S
    (full.trans (type_toType α).symm) (fun I sub ind eq => no I sub ind (eq.trans (type_toType α)))
  have edge : ∃ a∈W,∃ b∈W,G.Adj a b := by
    by_contra! missing
    exact no W ws (fun a ha b hb _ => missing a ha b hb) (hw.trans (type_toType α))
  obtain ⟨a,ha,b,hb,adj⟩ := edge
  obtain ⟨T,ts,ht,opp⟩ := all a ha b hb adj
  refine ⟨a,ws ha,b,ws hb,adj,?_⟩
  intro k δ small
  obtain ⟨I,sub,ind,eq⟩|⟨e,inT,incr⟩ := alternative γ hc nz G free T
    ((type_toType α).symm.le.trans ht.ge) k δ small
  · exact (no I (sub.trans ts) ind eq).elim
  · exact ⟨e,inT.trans ts,incr,fun z => opp _ (inT (Set.mem_range_self z))⟩
end
end W19UniversalBicliques
