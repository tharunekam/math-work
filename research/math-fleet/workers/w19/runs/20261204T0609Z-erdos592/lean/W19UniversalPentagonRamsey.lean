/- SPDX-License-Identifier: Apache-2.0
Conditional cases of the actual universe-polymorphic registered Ramsey family.
On every countable nonzero principal exponent, excluding an induced
pentagon in a prescribed full suborder yields an independent full copy.
-/
import W19PrincipalPentagons
import W19OrdinalFrontier
namespace W19UniversalPentagonRamsey
open Ordinal Set
universe u
noncomputable section

theorem on_full_set (γ : Ordinal.{u}) (hc : γ.card≤Cardinal.aleph0) (nz : γ≠0)
    (G : SimpleGraph (ω^(ω^γ)).ToType) (tri : G.CliqueFree 3) (S : Set (ω^(ω^γ)).ToType)
    (full : typeLT S=ω^(ω^γ)) (noFive : ¬∃ e : (SimpleGraph.cycleGraph 5) ↪g G,Set.range e⊆S) :
    ∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^γ) := by
  let α := (ω : Ordinal.{u})^(ω^γ)
  have c : α.card≤Cardinal.aleph0 := (W19OrdinalFrontier.countable_omega_power_iff _).mpr
    ((W19OrdinalFrontier.countable_omega_power_iff _).mpr hc)
  have : Countable α.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using c)
  have : Nonempty α.ToType := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [type_toType]; exact opow_ne_zero _ omega0_ne_zero)
  obtain ⟨I,sub,ind,eq⟩ := W19PrincipalPentagons.independent nz (type_toType α) G tri S
    (full.trans (type_toType α).symm) noFive
  exact ⟨I,sub,ind,eq.trans (type_toType α)⟩

theorem countergraph (γ : Ordinal.{u}) (hc : γ.card≤Cardinal.aleph0) (nz : γ≠0) :
    let α := (ω : Ordinal.{u})^(ω^γ)
    ¬OrdinalCardinalRamsey α α 3 ↔ ∃ G : SimpleGraph α.ToType,G.CliqueFree 3 ∧
      (∀ I : Set α.ToType,G.IsIndepSet I → typeLT I≠α) ∧
      ∀ S : Set α.ToType,typeLT S=α → ∃ e : (SimpleGraph.cycleGraph 5) ↪g G,Set.range e⊆S := by
  let α := (ω : Ordinal.{u})^(ω^γ)
  change ¬OrdinalCardinalRamsey α α 3 ↔ _
  have form : OrdinalCardinalRamsey α α 3 ↔ ∀ G : SimpleGraph α.ToType,G.CliqueFree 3 →
      ∃ I : Set α.ToType,G.IsIndepSet I ∧ typeLT I=α := by
    simpa using W19OrdinalCoreNarrow.ordinalCardinalRamsey_nat_iff α α 3
  rw [form]
  constructor
  · intro fail
    obtain ⟨G,h⟩ := Classical.not_forall.mp fail
    obtain ⟨free,no⟩ := Classical.not_imp.mp h
    have absent (I : Set α.ToType) (ind : G.IsIndepSet I) : typeLT I≠α := fun eq => no ⟨I,ind,eq⟩
    refine ⟨G,free,absent,?_⟩
    intro S full
    by_contra noFive
    obtain ⟨I,_,ind,eq⟩ := on_full_set γ hc nz G free S full noFive
    exact absent I ind eq
  · rintro ⟨G,free,no,_⟩ yes
    obtain ⟨I,ind,eq⟩ := yes G free
    exact no I ind eq
end
end W19UniversalPentagonRamsey
