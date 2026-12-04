/- SPDX-License-Identifier: Apache-2.0
An infinite sequence of block ultrafilters in a triangle-free graph
can be thinned until both iterated limits of adjacency vanish on every
pair. The two filters at a pair may have different underlying blocks.
-/
import W19OrdinalUltrafilter
import Mathlib.Data.Nat.Nth
namespace W19FilterThinning
open Filter Set W19FilterTriangles
universe u
variable {V : Type u}

def ascending (R : ℕ → ℕ → Prop) : SimpleGraph ℕ where
  Adj i j := (i < j ∧ R i j) ∨ (j < i ∧ R j i)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => h.elim (fun z => lt_irrefl i z.1) (fun z => lt_irrefl i z.1)⟩

theorem one_way (R : ℕ → ℕ → Prop) (forbid : ∀ i j k, R i j → R i k → ¬R j k) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, i<j → ¬ R (f i) (f j) := by
  classical
  have tf : (ascending R).CliqueFree 3 := by
    intro s h
    obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp h
    change (x<y ∧ R x y) ∨ (y<x ∧ R y x) at hxy
    change (x<z ∧ R x z) ∨ (z<x ∧ R z x) at hxz
    change (y<z ∧ R y z) ∨ (z<y ∧ R z y) at hyz
    rcases hxy with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hxz with ⟨_,_⟩ | ⟨_,_⟩ <;>
      rcases hyz with ⟨_,_⟩ | ⟨_,_⟩ <;> first | omega | solve_by_elim [forbid]
  obtain ⟨S,hs,hi⟩ := W19SmallRamsey.infinite_independent_of_triangleFree (ascending R) tf
  let f := Nat.nth (·∈S)
  have mono : StrictMono f := Nat.nth_strictMono hs
  have mem (i : ℕ) : f i∈S := Nat.nth_mem_of_infinite hs i
  exact ⟨f,mono,fun i j hij h => hi (mem i) (mem j) (mono hij).ne (Or.inl ⟨mono hij,h⟩)⟩

theorem both_ways (g : SimpleGraph V) (hg : g.CliqueFree 3) (U : ℕ → Ultrafilter V) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j, ¬ forward g (U (f i)) (U (f j)) := by
  let R (i j : ℕ) := forward g (U i) (U j)
  have no (i j k : ℕ) : R i j → R i k → ¬R j k := forbids g hg _ _ _
  obtain ⟨f,hf,h₁⟩ := one_way R no
  obtain ⟨q,hq,h₂⟩ := one_way (fun i j => R (f j) (f i))
    (fun i j k hji hki hkj => no _ _ _ hkj hki hji)
  refine ⟨f ∘ q,hf.comp hq,?_⟩
  intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · exact h₁ _ _ (hq h)
  · exact diagonal g hg _
  · exact h₂ _ _ h

theorem unlinked (g : SimpleGraph V) (hg : g.CliqueFree 3) (U : ℕ → Ultrafilter V) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i j,
      ∀ᶠ x in (U (f i) : Filter V), ∀ᶠ y in (U (f j) : Filter V), ¬g.Adj x y := by
  obtain ⟨f,hf,no⟩ := both_ways g hg U
  refine ⟨f,hf,?_⟩
  intro i j
  have nm : {x | ∀ᶠ y in (U (f j) : Filter V), g.Adj x y} ∉ U (f i) := no _ _
  have h : ∀ᶠ x in (U (f i) : Filter V), ¬∀ᶠ y in (U (f j) : Filter V), g.Adj x y :=
    (U (f i)).compl_mem_iff_notMem.mpr nm
  filter_upwards [h] with x hx
  exact (U (f j)).compl_mem_iff_notMem.mpr hx
end W19FilterThinning
