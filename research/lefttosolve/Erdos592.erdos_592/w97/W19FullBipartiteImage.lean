/- SPDX-License-Identifier: Apache-2.0 -/
import W19NeighborhoodPruning
import W19CliqueSubdivision

namespace W97FullBipartiteImage
open Ordinal Set SimpleGraph
open scoped SimpleGraph

universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- A full-order two-colorable induced subgraph of a principal ordinal
contains a full-order independent set. -/
theorem independent_of_two_colorable {β : Ordinal.{u}} (G : SimpleGraph V)
    (hV : typeLT V = ω ^ β) (S : Set V) (hS : typeLT S = ω ^ β)
    (c : S → Bool) (proper : ∀ x y : S, G.Adj x.val y.val → c x ≠ c y) :
    ∃ I : Set V, I ⊆ S ∧ G.IsIndepSet I ∧ typeLT I = ω ^ β := by
  classical
  obtain ⟨b,hb⟩ := W19PrincipalPartition.vertexPartition β c hS.ge
  let I : Set V := {v | ∃ hv : v ∈ S, c ⟨v,hv⟩ = b}
  refine ⟨I, fun v hv => hv.choose, ?_, ?_⟩
  · rintro x ⟨hx,hxb⟩ y ⟨hy,hyb⟩ _ xy
    exact proper ⟨x,hx⟩ ⟨y,hy⟩ xy (hxb.trans hyb.symm)
  · let incl (x : {t : S // c t = b}) : I :=
      ⟨x.val.val, x.val.property, x.property⟩
    exact le_antisymm ((type_set_le _).trans hV.le)
      (hb.trans (W19NeighborhoodPruning.monoBound incl (fun _ _ h => h)))

/-- Apply the full-order criterion to W19's actual induced one-subdivision. -/
theorem independent_of_full_subdivision {β : Ordinal.{u}} (G : SimpleGraph V)
    (hV : typeLT V = ω ^ β) (f : W19CliqueSubdivision.subdivision ↪g G)
    (full : typeLT (Set.range f) = ω ^ β) :
    ∃ I : Set V, I ⊆ Set.range f ∧ G.IsIndepSet I ∧ typeLT I = ω ^ β := by
  classical
  let R := Set.range f
  let pre (r : R) := Classical.choose r.property
  have hpre (r : R) : f (pre r) = r.val := Classical.choose_spec r.property
  let side : Sum ℕ W19CliqueSubdivision.Edge → Bool := Sum.elim (fun _ => false) (fun _ => true)
  refine independent_of_two_colorable G hV R full (fun r => side (pre r)) ?_
  intro x y xy
  have adj : W19CliqueSubdivision.subdivision.Adj (pre x) (pre y) :=
    f.map_rel_iff.mp (by simpa only [hpre] using xy)
  cases hx : pre x <;> cases hy : pre y <;>
    simp_all [side, W19CliqueSubdivision.subdivision, W19CliqueSubdivision.incidence]

end W97FullBipartiteImage
