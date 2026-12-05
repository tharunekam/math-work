noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
open EuclideanMidpointRigidity (Cubic MidpointJetEquations directions polynomial_coordinate_stationary)
namespace MidpointCatalogBridge.PolynomialRange

/-- On midpoint tensors, vanishing of the fourth directional derivative forces the first
to vanish, under the universal scalar law for tensor fields satisfying the two jet identities. -/
theorem directional_rigidity_of_raw_scalar_law (raw : MidpointCatalogJets.RawScalarJetAmplitudeLaw) :
    OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d Ω B openΩ smooth sym midpoint p s hs sub w fourth q hq
  obtain ⟨C, smoothC, agree⟩ := smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
    smooth (fun x hx ↦ symmetric_tensor (sym x hx))
  have hm := canonical_of_registered openΩ smooth.continuousOn smoothC agree midpoint
  have jets := MidpointJetEquations.of_midpoint openΩ smoothC hm
  let L := MidpointCatalogJets.tensorMap d
  have lift (xs : List (Space d)) (x : Space d) (hx : x ∈ Ω) :
      directions B xs x = (directions C xs x : Cubic d).val := by
    have same : B =ᶠ[𝓝 x] L ∘ C :=
      (show ∀ᶠ t in 𝓝 x, t ∈ Ω from openΩ.mem_nhds hx).mono fun t ht ↦ (agree t ht).symm
    have map := @EuclideanMidpointRigidity.directions.linear_map (Space d) (Cubic d)
      (ConnectionTensor d) _ _ (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
      (EuclideanMidpointRigidity.cubicNormedSpace d) _ _ Ω C openΩ smoothC L xs
    exact ((EuclideanMidpointRigidity.directions.congr_germ same xs).eq_of_nhds).trans (map hx)
  have vanish (x : Space d) (hx : x ∈ ball p s) : directions C [w,w,w,w] x = 0 := by
    apply Subtype.ext
    exact (lift [w,w,w,w] x (sub hx)).symm.trans (fourth x hx)
  have flat := polynomial_coordinate_stationary (MidpointCatalogJets.native_scalar_law_of_raw raw)
    isOpen_ball (convex_ball p s) (smoothC.mono sub) (jets.mono sub) w vanish hq
  exact (lift [w] q (sub hq)).trans (congrArg Subtype.val flat)

#print axioms directional_rigidity_of_raw_scalar_law
end MidpointCatalogBridge.PolynomialRange
end
