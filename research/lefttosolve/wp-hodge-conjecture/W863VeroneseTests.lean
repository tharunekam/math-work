import W863VeroneseDescent
import W863LinearPeriods
import W863TestRestriction

/-! Pullback by the ambient partial trace preserves the exact off-diagonal
test on a quadratic Veronese image, for every holomorphic homogeneous
parametrization admitted by the registration. -/

namespace W863VeroneseTests

open OMA.S_wp_hodge_conjecture W863SegreCalculus W863Veronese
open W863VeroneseDescent W863LinearPeriods W863TestRestriction W863SegreFactors

variable {n d k a b : ℕ} {X : Set (HSpace n)} {ω : AmbientForm (HSpace n) (2*k)}

theorem lift_law (hX : ProjAlg n X) (smooth : ∀ r : ℕ, ContDiff ℝ r ω)
    (law : Law X d k ω a b) : Law (image X) d k (pull (leftTraceMap n) ω) a b := by
  intro U g hg u hu
  obtain ⟨j,V,_,huV,_,small,ident⟩ := local_lift hX hg hu
  let f := fun t => projPt (g t)
  let h := fun t => projPt (col (g t) j)
  let D := fderiv ℝ f u
  let L := leftTraceMap n
  have point : h u = L (f u) := (ident u huV).1
  have deriv : fderiv ℝ h u = L.comp D := (ident u huV).2.2
  have tangent (v : HChartSpace d) : fderiv ℝ h u v = L (D v) := DFunLike.congr_fun deriv v
  obtain ⟨closed, weighted⟩ := law V (fun t => col (g t) j) small u huV
  constructor
  · intro v
    have eq := closed v
    change extDeriv ω (h u) (fun i => fderiv ℝ h u (v i)) = 0 at eq
    change extDeriv (pull L ω) (f u) (fun i => D (v i)) = 0
    rw [exterior_pull L ω (f u) ((smooth 1).differentiable one_ne_zero _)]
    change extDeriv ω (L (f u)) (fun i => L (D (v i))) = 0
    simpa only [point, tangent] using eq
  · intro z hz v
    have eq := weighted z hz v
    change ω (h u) (fun i => fderiv ℝ h u (z • v i)) =
      (z^a * (star z)^b) * ω (h u) (fun i => fderiv ℝ h u (v i)) at eq
    change ω (L (f u)) (fun i => L (D (z • v i))) =
      (z^a * (star z)^b) * ω (L (f u)) (fun i => L (D (v i)))
    simpa only [point, tangent] using eq

theorem pull_test (hX : ProjAlg n X) (test : OffDiagonalTest X d k ω) :
    OffDiagonalTest (image X) d k (pull (leftTraceMap n) ω) := by
  obtain ⟨smooth, a, b, degree, off, law⟩ := test
  exact ⟨fun r => smooth_pull _ _ (smooth r), a, b, degree, off, lift_law hX smooth law⟩

end W863VeroneseTests
