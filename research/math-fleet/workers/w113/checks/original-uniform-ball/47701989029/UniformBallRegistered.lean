import UniformBallWhole
import H1Bridge

open scoped BigOperators
namespace VegaFourBall

private theorem original_edges : ∀ i j : V, adj i j ↔ W113Vega13.FlatVega.graph i j := by decide

/-- The radius-2/25 neighborhood on the exact registered 13-vertex graph. -/
theorem original_uniform_ball (w : W113Vega13.Vertex → ℝ)
    (hw0 : ∀ v, 0≤w v) (hw : ∑ v,w v = 1)
    (hd : (∑ v, |w v - 1/13|) ≤ 2/25) : W113Vega13.SparseHalf w := by
  let f := W113Vega13.FlatVega.weights w
  have ff : (∑ i, f i)=1 := (W113Vega13.FlatVega.flatten.symm.sum_comp w).trans hw
  have fdist : (∑ i, |f i - uniform i|) ≤ 2/25 := by
    exact (W113Vega13.FlatVega.flatten.symm.sum_comp (fun v => |w v - 1/13|)).le.trans hd
  obtain ⟨s,hs,hm,he⟩ := outer_uniform_ball f (fun i => hw0 _) ff fdist
  apply W113Vega13.FlatVega.sparse_half_of_flat
  refine ⟨s,hs,hm,?_⟩
  unfold VegaTransport.form at he
  simp only [original_edges] at he
  unfold W113Vega13.AffineSelectors.energy
  linarith

end VegaFourBall
#print axioms VegaFourBall.original_uniform_ball
