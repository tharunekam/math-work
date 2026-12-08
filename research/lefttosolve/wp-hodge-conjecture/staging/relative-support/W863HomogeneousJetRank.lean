import W863ComplexAtlas
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Staged augmented homogeneous jet rank. Uses the existing registered
complex atlas; no analytic upgrade or coordinate minor hypothesis. -/
namespace W863HomogeneousJetRank

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas W863ComplexAtlas
open Filter
open scoped Topology

variable {n d : ℕ} {X : Set (HSpace n)}

theorem affine_pivot_one (c : Data d X) (j : Fin (n+1))
    (p : HChartSpace d) (hj : c.z p j ≠ 0) :
    affineMap c j p j = 1 := by
  change c.z p j / c.z p j = 1
  exact div_self hj

/-- The normalized homogeneous denominator row has identically zero
derivative. The equality with 1 holds on an entire neighborhood. -/
theorem affine_pivot_fderiv_zero (c : Data d X) (j : Fin (n+1))
    {p : HChartSpace d} (hp : p ∈ c.U) (hj : c.z p j ≠ 0)
    (v : HChartSpace d) :
    fderiv ℂ (affineMap c j) p v j = 0 := by
  have cz : ContinuousAt (fun t => c.z t j) p :=
    (continuous_apply j).continuousAt.comp
      (c.lift.2.1.differentiableAt (c.lift.1.mem_nhds hp)).continuousAt
  have he : (fun t => affineMap c j t j) =ᶠ[𝓝 p]
      (fun _ : HChartSpace d => (1 : ℂ)) :=
    (cz.eventually_ne hj).mono fun t ht => affine_pivot_one c j t ht
  have hzero : fderiv ℂ (fun t => affineMap c j t j) p = 0 := by
    rw [he.fderiv_eq]
    simp
  let P : (Fin (n+1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hd := P.hasFDerivAt.comp p (affineMap_diff c j hp hj).hasFDerivAt
  have hcomp : P.comp (fderiv ℂ (affineMap c j) p) = 0 :=
    hd.fderiv.symm.trans hzero
  exact congrArg (fun L : HChartSpace d →L[ℂ] ℂ => L v) hcomp

/-- The value vector and all d tangent columns are independent. This is
the augmented rank needed for simultaneous value-and-derivative equations
on homogeneous hyperplane coefficients in an arbitrary registered chart. -/
theorem augmented_jet_injective (c : Data d X) (j : Fin (n+1))
    {p : HChartSpace d} (hp : p ∈ c.U) (hj : c.z p j ≠ 0) :
    Function.Injective (fun a : ℂ × HChartSpace d =>
      a.1 • affineMap c j p + fderiv ℂ (affineMap c j) p a.2) := by
  intro a b hab
  have he := congrFun hab j
  have hfirst : a.1 = b.1 := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      affine_pivot_one c j p hj, mul_one,
      affine_pivot_fderiv_zero c j hp hj, add_zero] using he
  have hsecond : a.2 = b.2 := by
    apply affineMap_injective c j hp hj
    change a.1 • affineMap c j p + fderiv ℂ (affineMap c j) p a.2 =
      b.1 • affineMap c j p + fderiv ℂ (affineMap c j) p b.2 at hab
    rw [hfirst] at hab
    exact add_left_cancel hab
  exact Prod.ext hfirst hsecond

end W863HomogeneousJetRank
