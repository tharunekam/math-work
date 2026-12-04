/- SPDX-License-Identifier: Apache-2.0
Every full suborder of a principal ordinal countergraph has an induced six-cycle or Wagner graph.
-/
import W19PentagonEdgeFrame
import W19UniversalPentagonRamsey
namespace W19SixCycleOrWagner
open Ordinal Set
universe u
noncomputable section

def HasPattern {V : Type u} (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ e : SimpleGraph.cycleGraph 6 ↪g G,Set.range e⊆S) ∨
    (∃ e : W19WagnerTemplates.wagner ↪g G,Set.range e⊆S)

theorem anchored {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nz : γ≠0) (hV : typeLT V=ω^(ω^γ)) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S=typeLT V) (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) :
    ∃ a∈S,∃ b∈S,G.Adj a b ∧ ∃ T⊆S,typeLT T=typeLT V ∧
      ∀ c∈T,∀ d∈T,G.Adj c d →
        ∃ p q,∃ e : W19WagnerTemplates.model p q ↪g G,
          e 0=a ∧ e 4=b ∧ e 2=c ∧ e 6=d ∧ Set.range e⊆S := by
  obtain ⟨W,ws,hw,opp⟩ := W19PrincipalPentagons.centers nz hV G free S full no
  have edge : ∃ a∈W,∃ b∈W,G.Adj a b := by
    by_contra! none
    exact no _ ws (fun x hx y hy _ => none x hx y hy) hw
  obtain ⟨a,aw,b,bw,ab⟩ := edge
  obtain ⟨T,ts,ht,all⟩ := opp a aw b bw ab
  refine ⟨a,ws aw,b,ws bw,ab,T,ts,ht,?_⟩
  intro c hc d hd cd
  obtain ⟨fc,c0,c1,c3,cs⟩ := all c hc
  obtain ⟨fd,d0,d1,d3,ds⟩ := all d hd
  exact W19PentagonEdgeFrame.realize G free cd fc fd c0 c1 c3 d0 d1 d3 cs ds

theorem pattern {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nz : γ≠0) (hV : typeLT V=ω^(ω^γ)) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S=typeLT V) (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) :
    HasPattern G S := by
  obtain ⟨a,_,b,_,_,T,ts,ht,all⟩ := anchored nz hV G free S full no
  have edge : ∃ c∈T,∃ d∈T,G.Adj c d := by
    by_contra! none
    exact no _ ts (fun x hx y hy _ => none x hx y hy) ht
  obtain ⟨c,hc,d,hd,cd⟩ := edge
  obtain ⟨p,q,e,_,_,_,_,sub⟩ := all c hc d hd cd
  exact W19WagnerTemplates.transfer_in e sub

theorem alternative (γ : Ordinal.{u}) (hc : γ.card≤Cardinal.aleph0) (nz : γ≠0)
    (G : SimpleGraph (ω^(ω^γ)).ToType) (tri : G.CliqueFree 3) (S : Set (ω^(ω^γ)).ToType)
    (full : typeLT S=ω^(ω^γ)) :
    (∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^γ)) ∨ HasPattern G S := by
  classical
  by_cases yes : ∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^γ)
  · exact Or.inl yes
  push Not at yes
  let α := (ω : Ordinal.{u})^(ω^γ)
  have c : α.card≤Cardinal.aleph0 := (W19OrdinalFrontier.countable_omega_power_iff _).mpr
    ((W19OrdinalFrontier.countable_omega_power_iff _).mpr hc)
  have : Countable α.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using c)
  have : Nonempty α.ToType := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [type_toType]; exact opow_ne_zero _ omega0_ne_zero)
  exact Or.inr (pattern nz (type_toType α) G tri S (full.trans (type_toType α).symm)
    (fun I sub ind eq => yes I sub ind (eq.trans (type_toType α))))

theorem countergraph (γ : Ordinal.{u}) (hc : γ.card≤Cardinal.aleph0) (nz : γ≠0) :
    let α := (ω : Ordinal.{u})^(ω^γ)
    ¬OrdinalCardinalRamsey α α 3 ↔ ∃ G : SimpleGraph α.ToType,G.CliqueFree 3 ∧
      (∀ I : Set α.ToType,G.IsIndepSet I → typeLT I≠α) ∧
      ∀ S : Set α.ToType,typeLT S=α → HasPattern G S := by
  let α := (ω : Ordinal.{u})^(ω^γ)
  change ¬OrdinalCardinalRamsey α α 3 ↔ _
  have orig : OrdinalCardinalRamsey α α 3 ↔ ∀ G : SimpleGraph α.ToType,G.CliqueFree 3 →
      ∃ I : Set α.ToType,G.IsIndepSet I ∧ typeLT I=α := by
    simpa using W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff α α 3
  rw [orig]
  constructor
  · intro fail
    obtain ⟨G,abs⟩ := Classical.not_forall.mp fail
    obtain ⟨free,no⟩ := Classical.not_imp.mp abs
    exact ⟨G,free,fun I ind eq=>no ⟨I,ind,eq⟩,fun S full =>
      (alternative γ hc nz G free S full).resolve_left (fun ⟨I,_,ind,eq⟩=>no ⟨I,ind,eq⟩)⟩
  · rintro ⟨G,free,no,_⟩ yes
    obtain ⟨I,ind,eq⟩ := yes G free
    exact no I ind eq
end
end W19SixCycleOrWagner
