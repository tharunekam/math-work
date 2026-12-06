import W863SmoothChartLift
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! The chart tests in the registered hypothesis descend to arbitrary lower
dimensional holomorphic lifts in a subset. Both parts use the same global
weight witnesses a,b. No immersion or smoothness condition on that subset
is required for this restriction. -/

namespace W863TestRestriction

open OMA.S_wp_hodge_conjecture

noncomputable def project {h d : ℕ} (hd : h ≤ d) : HChartSpace d →L[ℂ] HChartSpace h :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (i.castLE hd)

noncomputable def extend (h d : ℕ) : HChartSpace h →L[ℂ] HChartSpace d :=
  ContinuousLinearMap.pi fun i =>
    if hi : i.val < h then ContinuousLinearMap.proj (⟨i.val, hi⟩ : Fin h) else 0

theorem project_extend {h d : ℕ} (hd : h ≤ d) (u : HChartSpace h) :
    project hd (extend h d u) = u := by
  funext i
  change (if hi : i.val < h then
    (ContinuousLinearMap.proj (⟨i.val, hi⟩ : Fin h) : HChartSpace h →L[ℂ] ℂ) else 0) u = u i
  simp only [dif_pos i.isLt, ContinuousLinearMap.proj_apply]

/-- The two clauses for a fixed global type (a,b), without any extra
extension choice or alternation hypothesis. -/
def Law {n : ℕ} (X : Set (HSpace n)) (d k : ℕ) (ω : AmbientForm (HSpace n) (2*k))
    (a b : ℕ) : Prop :=
  ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
    HolLiftInto X U g → ∀ u ∈ U,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f u
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        ω (f u) (fun j => D (z • v j)) = (z^a * (star z)^b) * ω (f u) (fun j => D (v j))

theorem law_restrict {n d h k a b : ℕ} {X Y : Set (HSpace n)} (sub : Y ⊆ X) (hd : h ≤ d)
    {ω : AmbientForm (HSpace n) (2*k)} (law : Law X d k ω a b) : Law Y h k ω a b := by
  intro U g lift u hu
  let P := project hd
  let Q := extend h d
  let G := g ∘ P
  let W := P ⁻¹' U
  let f := fun t => projPt (g t)
  have split (v : HChartSpace h) : P (Q v) = v := project_extend hd v
  have big : HolLiftInto X W G :=
    ⟨lift.1.preimage P.continuous, lift.2.1.comp P.differentiable.differentiableOn (fun _ ha => ha),
      fun t ht => ⟨(lift.2.2 (P t) ht).1, sub (lift.2.2 (P t) ht).2⟩⟩
  have hu' : Q u ∈ W := by
    change P (Q u) ∈ U
    rwa [split]
  have hg : DifferentiableAt ℂ g u := (lift.2.1 u hu).differentiableAt (lift.1.mem_nhds hu)
  have df : DifferentiableAt ℝ f u :=
    ((W863SmoothChartLift.contDiffAt_projPt (lift.2.2 u hu).1 1).differentiableAt_one).comp u
      (hg.restrictScalars ℝ)
  have deriv : HasFDerivAt f (fderiv ℝ f u) ((P.restrictScalars ℝ) (Q u)) := by
    change HasFDerivAt f _ (P (Q u))
    rw [split]
    exact df.hasFDerivAt
  let D := fderiv ℝ f u
  let A := fderiv ℝ (fun t => projPt (G t)) (Q u)
  have chain : A = D.comp (P.restrictScalars ℝ) :=
    (deriv.comp (Q u) (P.restrictScalars ℝ).hasFDerivAt).fderiv
  have factor (v : HChartSpace d) : A v = D (P v) := DFunLike.congr_fun chain v
  have unrot (v : HChartSpace h) : A (Q v) = D v := by rw [factor, split]
  have rot (z : ℂ) (v : HChartSpace h) : A (z • Q v) = D (z • v) := by
    rw [factor, map_smul, split]
  have point : projPt (G (Q u)) = f u := congrArg f (split u)
  obtain ⟨closed, weighted⟩ := law W G big (Q u) hu'
  constructor
  · intro v
    have result := closed (fun i => Q (v i))
    change extDeriv ω (projPt (G (Q u))) (fun i => A (Q (v i))) = 0 at result
    simpa only [point, unrot] using result
  · intro z hz v
    have result := weighted z hz (fun i => Q (v i))
    change ω (projPt (G (Q u))) (fun i => A (z • Q (v i))) =
      (z^a * (star z)^b) * ω (projPt (G (Q u))) (fun i => A (Q (v i))) at result
    simpa only [point, rot, unrot] using result

/-- The precise registered OffDiagonalTest, with the same ambient form and the
same rotation weight, is inherited by a smaller domain dimension. -/
theorem restrict {n d h k : ℕ} {X Y : Set (HSpace n)} (sub : Y ⊆ X) (hd : h ≤ d)
    {ω : AmbientForm (HSpace n) (2*k)} (test : OffDiagonalTest X d k ω) :
    OffDiagonalTest Y h k ω := by
  obtain ⟨smooth, a, b, degree, off, law⟩ := test
  exact ⟨smooth, a, b, degree, off, law_restrict sub hd law⟩

end W863TestRestriction
