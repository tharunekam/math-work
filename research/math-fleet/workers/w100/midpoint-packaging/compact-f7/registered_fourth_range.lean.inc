noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
open EuclideanMidpointRigidity (Cubic K QuarticOn fixedDirections directionProfile directions
  sliceMap fixed_slice_constant weighted_killing_order)
namespace MidpointCatalogBridge.PolynomialRange

theorem registered_range_fourth_derivative :
    OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d Ω B openΩ smooth sym midpoint p s hs sub z fixedZ y hy v q hq
  obtain ⟨C, smoothC, agree⟩ := smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
    smooth (fun x hx ↦ symmetric_tensor (sym x hx))
  have hm := canonical_of_registered openΩ smooth.continuousOn smoothC agree midpoint
  have hQ := QuarticOn.of_midpoint openΩ (smoothC.of_le (by
    rw [← WithTop.coe_ofNat (α := ℕ∞) 2]
    exact WithTop.coe_le_coe.mpr le_top)) hm
  let L := tensorMap d
  have lift (xs : List (Space d)) (x : Space d) (hx : x ∈ Ω) :
      directions B xs x = (directions C xs x : Cubic d).val := by
    have same : B =ᶠ[𝓝 x] L ∘ C :=
      (show ∀ᶠ t in 𝓝 x, t ∈ Ω from openΩ.mem_nhds hx).mono fun t ht ↦ (agree t ht).symm
    have map := @EuclideanMidpointRigidity.directions.linear_map (Space d) (Cubic d)
      (ConnectionTensor d) _ _ (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
      (EuclideanMidpointRigidity.cubicNormedSpace d) _ _ Ω C openΩ smoothC L xs
    exact ((EuclideanMidpointRigidity.directions.congr_germ same xs).eq_of_nhds).trans (map hx)
  have derivative (x : Space d) (hx : x ∈ Ω) (u : Space d) :
      ((fderiv ℝ C x u : Cubic d) : ConnectionTensor d) = fderiv ℝ B x u :=
    (lift [u] x hx).symm
  have nativeFixed : z ∈ fixedDirections C (ball p s) := by
    intro x hx
    refine ⟨Subtype.ext ((derivative x (sub hx) z).trans (fixedZ x hx).1), ?_⟩
    intro l w
    change ((fderiv ℝ C x l : Cubic d) : ConnectionTensor d) z w = 0
    rw [derivative x (sub hx)]
    exact (fixedZ x hx).2 l w
  let A := sliceMap z (C y)
  have hA (x : Space d) (hx : x ∈ ball p s) (a : Space d) : K (C x) z a = A a :=
    DFunLike.congr_fun (fixed_slice_constant isOpen_ball (convex_ball p s).isPreconnected
      (smoothC.mono sub) nativeFixed hy hx) a
  have killing (x : Space d) (hx : x ∈ ball p s) (a : Space d) :
      directionProfile a (fderiv ℝ C x (A a)) = 0 :=
    hA x hx a ▸ EuclideanMidpointRigidity.FixedAxis.weighted_killing (hQ (sub hx))
      (nativeFixed x hx).1 (nativeFixed x hx).2 a
  have order := weighted_killing_order isOpen_ball (smoothC.mono sub) A killing hq v
  have product : B y z v = A v :=
    congrArg (fun c : ConnectionTensor d ↦ c z v) (agree y (sub hy)).symm
  change directions B [B y z v, B y z v, B y z v, B y z v] q = 0
  rw [product]
  exact (lift [A v,A v,A v,A v] q (sub hq)).trans (congrArg Subtype.val order)

end MidpointCatalogBridge.PolynomialRange
end

theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1.H1 :=
  MidpointCatalogBridge.PolynomialRange.registered_range_fourth_derivative
