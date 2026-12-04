/- SPDX-License-Identifier: Apache-2.0
Every full suborder of a principal countergraph contains an induced hexagon.
The ordered version realizes countably many mutually anticomplete copies.
-/
import W19PentagonRing
import W19PentagonRingHost
import W19TwinFreePullback
import W19OrderedFinitePatterns
namespace W19InducedHexagons
open Ordinal Set
universe u
noncomputable section

theorem pattern {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nz : γ≠0) (hV : typeLT V=ω^(ω^γ)) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S=typeLT V) (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V) :
    ∃ e : SimpleGraph.cycleGraph 6 ↪g G,Set.range e⊆S := by
  obtain ⟨f,sub,tf,ab,legs,ring⟩ := W19PentagonRingHost.realize nz hV G free S full no
  obtain ⟨e⟩ := W19PentagonRing.hexagon (G.comap f) tf legs ab ring
  refine ⟨W19TwinFreePullback.cycle6 f e,?_⟩
  rintro v ⟨i,rfl⟩
  exact sub ⟨e i,rfl⟩

theorem multiple {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nz : γ≠0) (hV : typeLT V=ω^(ω^γ)) (G : SimpleGraph V) (free : G.CliqueFree 3)
    (S : Set V) (full : typeLT S=typeLT V) (no : ∀ I⊆S,G.IsIndepSet I → typeLT I≠typeLT V)
    (floor : ℕ→V) :
    ∃ e : ℕ→(SimpleGraph.cycleGraph 6) ↪g G,
      (∀ n,Set.range (e n)⊆S ∧ ∀ j,floor n<e n j) ∧
      ∀ i j,i<j → ∀ x y,e i x<e j y ∧ ¬G.Adj (e i x) (e j y) := by
  apply W19OrderedFinitePatterns.assemble hV G free S full no (fun _ => 6) (fun _ => SimpleGraph.cycleGraph 6) floor
  intro _ U us hu
  exact pattern nz hV G free U hu (fun I h => no I (h.trans us))

theorem alternative (γ : Ordinal.{u}) (hc : γ.card≤Cardinal.aleph0) (nz : γ≠0)
    (G : SimpleGraph (ω^(ω^γ)).ToType) (tri : G.CliqueFree 3) (S : Set (ω^(ω^γ)).ToType)
    (full : typeLT S=ω^(ω^γ)) :
    (∃ I⊆S,G.IsIndepSet I ∧ typeLT I=ω^(ω^γ)) ∨ ∃ e : SimpleGraph.cycleGraph 6 ↪g G,Set.range e⊆S := by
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
      ∀ S : Set α.ToType,typeLT S=α → ∃ e : SimpleGraph.cycleGraph 6 ↪g G,Set.range e⊆S := by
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
end W19InducedHexagons
