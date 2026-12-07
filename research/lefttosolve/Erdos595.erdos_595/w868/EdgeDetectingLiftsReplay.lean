import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace Erdos595
open SimpleGraph
def IsCountableUnionOfTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i
end Erdos595

namespace W868.EdgeDetectingLifts

open SimpleGraph

universe u v

/-- If countably many maps detect every edge of `G` somewhere in `H`, a
countable triangle-free edge cover of `H` pulls back to one of `G`. The maps
may identify vertices and need not preserve edges outside the detected ones. -/
theorem pullback_cover {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : ℕ → V → W)
    (detects : ∀ x y, G.Adj x y → ∃ n, H.Adj (f n x) (f n y))
    (covered : Erdos595.IsCountableUnionOfTriangleFree H) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  obtain ⟨K, free, union⟩ := covered
  let layer (ij : ℕ × ℕ) : SimpleGraph V := G ⊓ (K ij.2).comap (f ij.1)
  have safe (ij : ℕ × ℕ) : (layer ij).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := is3Clique_iff.mp hs
    exact free ij.2 {f ij.1 x, f ij.1 y, f ij.1 z}
      (is3Clique_triple_iff.mpr ⟨xy.2, xz.2, yz.2⟩)
  refine ⟨fun n => layer (Nat.unpair n), fun n => safe (Nat.unpair n), ?_⟩
  ext x y
  rw [iSup_adj]
  constructor
  · intro edge
    obtain ⟨n, hit⟩ := detects x y edge
    rw [union, iSup_adj] at hit
    obtain ⟨j, hj⟩ := hit
    refine ⟨Nat.pair n j, ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨edge, hj⟩
  · rintro ⟨_, h⟩
    exact h.1

end W868.EdgeDetectingLifts

#print axioms W868.EdgeDetectingLifts.pullback_cover
