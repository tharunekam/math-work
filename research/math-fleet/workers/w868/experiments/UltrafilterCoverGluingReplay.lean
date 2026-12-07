import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace Erdos595
open SimpleGraph
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595

namespace W868.UltrafilterGluing

open Filter SimpleGraph

universe u v

/-- Countable completeness makes the ultrafilter select a common index
from an eventually true countable disjunction. -/
theorem eventual_nat_witness {I : Type u} (U : Ultrafilter I)
    [CountableInterFilter (U : Filter I)] (P : I → ℕ → Prop)
    (exists_large : ∀ᶠ i in (U : Filter I), ∃ n, P i n) :
    ∃ n, ∀ᶠ i in (U : Filter I), P i n := by
  classical
  by_contra none
  have missed : ∀ n, ∀ᶠ i in (U : Filter I), ¬ P i n := fun n =>
    Ultrafilter.eventually_not.mpr (fun hit => none ⟨n, hit⟩)
  have simultaneous : ∀ᶠ i in (U : Filter I), ∀ n, ¬ P i n :=
    eventually_countable_forall.mpr missed
  obtain ⟨i, ⟨n, hn⟩, hno⟩ := (exists_large.and simultaneous).exists
  exact hno n hn

/-- Triangle-free layers are allowed to fail on an ultrafilter-small set.
If every edge is locally covered on a large set, the whole graph is covered. -/
theorem cover_of_eventual_layers {I : Type u} {V : Type v} (U : Ultrafilter I)
    [CountableInterFilter (U : Filter I)] (G : SimpleGraph V)
    (H : I → ℕ → SimpleGraph V)
    (free : ∀ n, ∀ᶠ i in (U : Filter I), (H i n).CliqueFree 3)
    (detected : ∀ x y, G.Adj x y → ∀ᶠ i in (U : Filter I), ∃ n, (H i n).Adj x y) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let layer (n : ℕ) : SimpleGraph V := {
    Adj x y := G.Adj x y ∧ ∀ᶠ i in (U : Filter I), (H i n).Adj x y
    symm := ⟨fun _ _ e => ⟨e.1.symm, e.2.mono (fun _ h => h.symm)⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  refine ⟨layer, ?_, ?_⟩
  · intro n s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hs
    have together := (((free n).and xy.2).and xz.2).and yz.2
    obtain ⟨i, ⟨⟨fr, a⟩, b⟩, c⟩ := together.exists
    exact fr {x,y,z} (is3Clique_triple_iff.mpr ⟨a,b,c⟩)
  · ext x y
    rw [iSup_adj]
    constructor
    · intro e
      obtain ⟨n, h⟩ := eventual_nat_witness U (fun i n => (H i n).Adj x y) (detected x y e)
      exact ⟨n, e, h⟩
    · rintro ⟨n, hn⟩
      exact hn.1

/-- Fine countably complete ultrafilter compactness for the original Erdos 595
cover predicate. The sets may overlap, and only almost all need be coverable. -/
theorem cover_of_fine_family {I : Type u} {V : Type v} (U : Ultrafilter I)
    [CountableInterFilter (U : Filter I)] (G : SimpleGraph V) (S : I → Set V)
    (fine : ∀ x, ∀ᶠ i in (U : Filter I), x ∈ S i)
    (covered : ∀ᶠ i in (U : Filter I), Erdos595.IsCountableUnionOfTriangleFree (G.induce (S i))) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  have pick (i : I) : ∃ K : ℕ → SimpleGraph (S i),
      Erdos595.IsCountableUnionOfTriangleFree (G.induce (S i)) →
        (∀ n, (K n).CliqueFree 3) ∧ G.induce (S i) = ⨆ n, K n := by
    by_cases good : Erdos595.IsCountableUnionOfTriangleFree (G.induce (S i))
    · obtain ⟨K, fr, eqn⟩ := good
      exact ⟨K, fun _ => ⟨fr, eqn⟩⟩
    · exact ⟨fun _ => ⊥, fun h => (good h).elim⟩
  choose K spec using pick
  let H (i : I) (n : ℕ) : SimpleGraph V := {
    Adj x y := ∃ (hx : x ∈ S i) (hy : y ∈ S i), (K i n).Adj ⟨x,hx⟩ ⟨y,hy⟩
    symm := ⟨by
      rintro x y ⟨hx,hy,edge⟩
      exact ⟨hy,hx,edge.symm⟩⟩
    loopless := ⟨by
      rintro x ⟨hx,hy,edge⟩
      exact edge.ne rfl⟩ }
  apply cover_of_eventual_layers U G H
  · intro n
    filter_upwards [covered] with i good
    intro s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hs
    obtain ⟨hx,hy,a⟩ := xy
    obtain ⟨_,hz,b⟩ := xz
    obtain ⟨_,_,c⟩ := yz
    exact (spec i good).1 n {⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩} (is3Clique_triple_iff.mpr ⟨a,b,c⟩)
  · intro x y e
    filter_upwards [fine x, fine y, covered] with i hx hy good
    have edge : (G.induce (S i)).Adj ⟨x,hx⟩ ⟨y,hy⟩ := e
    rw [(spec i good).2, iSup_adj] at edge
    obtain ⟨n, hn⟩ := edge
    exact ⟨n,hx,hy,hn⟩

/-- If the full graph admits no countable triangle-free cover, almost every
member of any fine countably complete ultrafilter family also admits none. -/
theorem eventually_noncoverable {I : Type u} {V : Type v} (U : Ultrafilter I)
    [CountableInterFilter (U : Filter I)] (G : SimpleGraph V) (S : I → Set V)
    (fine : ∀ x, ∀ᶠ i in (U : Filter I), x ∈ S i)
    (bad : ¬ Erdos595.IsCountableUnionOfTriangleFree G) :
    ∀ᶠ i in (U : Filter I), ¬ Erdos595.IsCountableUnionOfTriangleFree (G.induce (S i)) :=
  Ultrafilter.eventually_not.mpr (fun good => bad (cover_of_fine_family U G S fine good))

end W868.UltrafilterGluing

#print axioms W868.UltrafilterGluing.eventual_nat_witness
#print axioms W868.UltrafilterGluing.cover_of_eventual_layers
#print axioms W868.UltrafilterGluing.cover_of_fine_family
#print axioms W868.UltrafilterGluing.eventually_noncoverable
