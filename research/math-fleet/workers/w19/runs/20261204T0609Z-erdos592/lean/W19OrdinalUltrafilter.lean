/- SPDX-License-Identifier: Apache-2.0
Every suborder of type omega^a supports an ultrafilter all of whose
members have that full type inside the suborder. Ordered mass survives
the finite intersections needed for simultaneous graph decisions.
-/
import W19FreedomBounds
import W19FilterTriangles
namespace W19OrdinalUltrafilter
open Ordinal Set Filter
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

theorem remainder_inter (a : Ordinal.{u}) (S X Y : Set V)
    (hx : typeLT (S \ X : Set V)<ω^a) (hy : typeLT (S \ Y : Set V)<ω^a) :
    typeLT (S \ (X∩Y) : Set V)<ω^a := by
  apply W19FreedomBounds.type_lt_of_two_parts _ (fun x => x∈X)
  · apply (Ordinal.type_mono (t := S \ Y) ?_).trans_lt hy
    intro w hw
    exact ⟨hw.1.1,fun h => hw.1.2 ⟨hw.2,h⟩⟩
  · apply (Ordinal.type_mono (t := S \ X) ?_).trans_lt hx
    intro w hw
    exact ⟨hw.1.1,hw.2⟩

noncomputable def coSmall (S : Set V) (a : Ordinal.{u}) : Filter V where
  sets := {X | typeLT (S \ X : Set V)<ω^a}
  univ_sets := by
    change typeLT (S \ Set.univ : Set V)<ω^a
    rw [show S \ Set.univ = ∅ by ext; simp,Ordinal.type_eq_zero_of_empty]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  sets_of_superset := by
    intro X Y hx hxy
    exact (Ordinal.type_mono (show S \ Y ⊆ S \ X from fun _ h => ⟨h.1,fun h' => h.2 (hxy h')⟩)).trans_lt hx
  inter_sets := fun hx hy => remainder_inter _ _ _ _ hx hy

theorem exists_full (S : Set V) (a : Ordinal.{u}) (hs : typeLT S=ω^a) :
    ∃ U : Ultrafilter V, S∈U ∧ ∀ T∈U, typeLT (S∩T : Set V)=ω^a := by
  classical
  have proper : (coSmall S a).NeBot := by
    apply Filter.neBot_iff.mpr
    intro eq
    have hem := Filter.empty_mem_iff_bot.mpr eq
    change typeLT (S \ (∅ : Set V) : Set V)<ω^a at hem
    rw [show S \ (∅ : Set V)=S by ext; simp,hs] at hem
    exact (lt_irrefl _ hem)
  obtain ⟨U,hU⟩ := @Ultrafilter.exists_le _ (coSmall S a) proper
  refine ⟨U,hU (show S∈coSmall S a from ?_),?_⟩
  · change typeLT (S \ S : Set V)<ω^a
    rw [show S \ S=∅ by ext; simp,Ordinal.type_eq_zero_of_empty]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  · intro T ht
    apply le_antisymm ((Ordinal.type_mono Set.inter_subset_left).trans hs.le)
    by_contra! low
    have hc : Tᶜ ∈ coSmall S a := by
      change typeLT (S \ Tᶜ : Set V)<ω^a
      rw [show S \ Tᶜ=S∩T by ext; simp]; exact low
    exact U.compl_mem_iff_notMem.mp (hU hc) ht
end W19OrdinalUltrafilter
