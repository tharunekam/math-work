import AnchorBridge
import H1Bridge

open scoped BigOperators

namespace N3Anchor
set_option maxRecDepth 100000 in
private theorem graph_agrees : ∀ i j : Fin 13, G i j ↔ W113Vega13.FlatVega.graph i j := by
  decide +kernel

theorem original_sparse_half_near_anchor {g : List Anchor} (hg : g ∈ groups)
    {a : Anchor} (ha : a ∈ g) (w : W113Vega13.Vertex → ℝ) (hw : W113Vega13.Admissible w)
    (hd : (∑ i, |vector a.denominator a.center i - W113Vega13.FlatVega.weights w i|) ≤ 42/3025) :
    W113Vega13.SparseHalf w := by
  apply W113Vega13.FlatVega.sparse_half_of_flat
  obtain ⟨s,hc,ht,hq⟩ := sparse_half_near_anchor hg ha (W113Vega13.FlatVega.weights w)
    (fun i => hw.nonneg (W113Vega13.FlatVega.flatten.symm i))
    (W113Vega13.FlatVega.weights_mass w hw) hd
  refine ⟨s,hc,ht,?_⟩
  have he : VegaTransport.form G s s = W113Vega13.AffineSelectors.energy W113Vega13.FlatVega.graph s := by
    unfold VegaTransport.form W113Vega13.AffineSelectors.energy
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [graph_agrees i j]
  rw [← he]
  linarith
end N3Anchor

#print axioms N3Anchor.original_sparse_half_near_anchor
