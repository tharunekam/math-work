/- SPDX-License-Identifier: Apache-2.0
Thinning indexed block limits at their full ordinal rank is exactly as
strong as the registered triangle partition relation on the index order.
-/
import W19FilterThinning
namespace W19OrderedFilterThinning
open Ordinal Set Filter W19FilterTriangles W19OrdinalCoreNarrow
universe u v

def ascending {I : Type u} [LinearOrder I] (R : I → I → Prop) : SimpleGraph I where
  Adj i j := (i < j ∧ R i j) ∨ (j < i ∧ R j i)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => h.elim (fun z => lt_irrefl i z.1) (fun z => lt_irrefl i z.1)⟩

theorem one_way {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (arrow : OrdinalCardinalRamsey (typeLT I) (typeLT I) 3)
    (R : I → I → Prop) (forbid : ∀ i j k, R i j → R i k → ¬R j k) :
    ∃ f : I → I, StrictMono f ∧ ∀ i j, i<j → ¬R (f i) (f j) := by
  classical
  have tf : (ascending R).CliqueFree 3 := by
    intro s h
    obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp h
    change (x < y ∧ R x y) ∨ (y < x ∧ R y x) at hxy
    change (x < z ∧ R x z) ∨ (z < x ∧ R z x) at hxz
    change (y < z ∧ R y z) ∨ (z < y ∧ R z y) at hyz
    rcases hxy with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hxz with ⟨_,_⟩ | ⟨_,_⟩ <;>
      rcases hyz with ⟨_,_⟩ | ⟨_,_⟩ <;> first | solve_by_elim [forbid] | exact (lt_asymm ‹x<y› (lt_trans ‹y<z› ‹z<x›)) | exact (lt_asymm ‹y<x› (lt_trans ‹x<z› ‹z<y›))
  obtain ⟨S,hi,ht⟩ := (ordinalCardinalRamsey_nat_iff_on _ _ _ (V := I) rfl).mp arrow _ tf
  obtain ⟨e⟩ := Ordinal.type_eq.mp ht.symm
  let iso := OrderIso.ofRelIsoLT e
  let f := fun i : I => (iso i).val
  have hf : StrictMono f := fun _ _ h => iso.strictMono h
  exact ⟨f,hf,fun i j hij h => hi (iso i).property (iso j).property (hf hij).ne (Or.inl ⟨hf hij,h⟩)⟩

theorem unlinked {I : Type u} [LinearOrder I] [WellFoundedLT I] {V : Type v}
    (arrow : OrdinalCardinalRamsey (typeLT I) (typeLT I) 3)
    (g : SimpleGraph V) (hg : g.CliqueFree 3) (U : I → Ultrafilter V) :
    ∃ f : I → I, StrictMono f ∧ ∀ i j,
      ∀ᶠ x in (U (f i) : Filter V), ∀ᶠ y in (U (f j) : Filter V), ¬g.Adj x y := by
  let R (i j : I) := forward g (U i) (U j)
  have no (i j k : I) : R i j → R i k → ¬R j k := forbids g hg _ _ _
  obtain ⟨f,hf,h₁⟩ := one_way arrow R no
  obtain ⟨q,hq,h₂⟩ := one_way arrow (fun i j => R (f j) (f i))
    (fun i j k hji hki hkj => no _ _ _ hkj hki hji)
  refine ⟨f ∘ q,hf.comp hq,?_⟩
  intro i j
  have neq : ¬ R (f (q i)) (f (q j)) := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact h₁ _ _ (hq h)
    · exact diagonal g hg _
    · exact h₂ _ _ h
  have ev : ∀ᶠ x in (U (f (q i)) : Filter V), ¬∀ᶠ y in (U (f (q j)) : Filter V), g.Adj x y :=
    (U (f (q i))).compl_mem_iff_notMem.mpr neq
  filter_upwards [ev] with x hx
  exact (U (f (q j))).compl_mem_iff_notMem.mpr hx

theorem iff_unlinked (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    OrdinalCardinalRamsey (typeLT I) (typeLT I) 3 ↔
      ∀ (g : SimpleGraph I), g.CliqueFree 3 → ∀ U : I → Ultrafilter I,
        ∃ f : I → I, StrictMono f ∧ ∀ i j,
          ∀ᶠ x in (U (f i) : Filter I), ∀ᶠ y in (U (f j) : Filter I), ¬g.Adj x y := by
  refine ⟨fun h g hg U => unlinked h g hg U,?_⟩
  intro test
  apply (ordinalCardinalRamsey_nat_iff_on _ _ _ (V := I) rfl).mpr
  intro g hg
  obtain ⟨f,hf,he⟩ := test g hg (fun x => pure x)
  refine ⟨Set.range f,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    simpa using he i j
  · apply le_antisymm (Ordinal.type_set_le _)
    exact W19NeighborhoodPruning.monoBound (fun i => (⟨f i,i,rfl⟩ : Set.range f)) (fun _ _ h => hf h)
end W19OrderedFilterThinning
