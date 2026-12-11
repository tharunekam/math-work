import W863Veronese
import W863VeroneseAlgebra
import W863SegreDifferential
import W863VeroneseDescent
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! The quadratic projective embedding carries every registered smooth
projective variety to another of the same dimension. The left partial trace
is linear on the entire ambient matrix space and retracts the embedded
variety, so differentiating the local inverse identity reflects immersion. -/
namespace W863Veronese

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus
open Set Filter
open scoped Topology BigOperators

variable {n d : ℕ}

theorem differentiableAt_leftTrace (M : HSpace (dim n n)) :
    DifferentiableAt ℝ (leftTrace n n) M :=
  (W863VeroneseDescent.leftTraceMap n).differentiableAt

theorem differentiableAt_squareLift {g : HChartSpace d → Coordinates n}
    {u : HChartSpace d} (hg : DifferentiableAt ℂ g u) :
    DifferentiableAt ℂ (fun t => tensor (g t) (g t)) u := by
  apply differentiableAt_pi.mpr
  intro q
  have h₁ : DifferentiableAt ℂ (fun t => g t ((index n n).symm q).1) u :=
    (differentiableAt_apply ((index n n).symm q).1 (g u)).comp u hg
  have h₂ : DifferentiableAt ℂ (fun t => g t ((index n n).symm q).2) u :=
    (differentiableAt_apply ((index n n).symm q).2 (g u)).comp u hg
  change DifferentiableAt ℂ (fun t => g t ((index n n).symm q).1 * g t ((index n n).symm q).2) u
  exact h₁.fun_mul h₂

theorem trace_of_projAlg {X : Set (HSpace n)} (halg : ProjAlg n X) :
    ∀ x ∈ X, trace x = 1 := by
  obtain ⟨_, _, points⟩ := halg
  intro x hx
  obtain ⟨z,hz,rfl,_⟩ := (points x).mp hx
  exact trace_projPt hz

theorem injective_square_fderiv {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → Coordinates n} (lift : HolLiftInto X U g)
    (u : HChartSpace d) (hu : u ∈ U)
    (original : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    Function.Injective (fderiv ℝ (fun t => projPt (tensor (g t) (g t))) u) := by
  let f : HChartSpace d → HSpace (dim n n) := fun t => projPt (tensor (g t) (g t))
  let p : HChartSpace d → HSpace n := fun t => projPt (g t)
  have hg := (lift.2.1 u hu).differentiableAt (lift.1.mem_nhds hu)
  have hn := (lift.2.2 u hu).1
  have hf : DifferentiableAt ℝ f u := by
    change DifferentiableAt ℝ (fun t => projPt (tensor (g t) (g t))) u
    exact (W863SegreDifferential.differentiableAt_projector (tensor (g u) (g u)) (tensor_ne_zero hn hn)).comp u
      ((differentiableAt_squareLift hg).restrictScalars ℝ)
  have near : (leftTrace n n ∘ f) =ᶠ[𝓝 u] p := by
    filter_upwards [lift.1.mem_nhds hu] with t ht
    change leftTrace n n (projPt (tensor (g t) (g t))) = projPt (g t)
    rw [projPt_tensor, leftTrace_matrixTensor _ _ (trace_projPt (lift.2.2 t ht).1)]
  have deriv : fderiv ℝ p u = (fderiv ℝ (leftTrace n n) (f u)).comp (fderiv ℝ f u) :=
    near.fderiv_eq.symm.trans (fderiv_comp u (differentiableAt_leftTrace _) hf)
  intro a b hab
  apply original
  change fderiv ℝ p u a = fderiv ℝ p u b
  rw [deriv]
  exact congrArg (fun w => fderiv ℝ (leftTrace n n) (f u) w) hab

theorem smoothProj_image {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmoothProj (dim n n) d (image X) := by
  obtain ⟨alg,conn,charts⟩ := hX
  have ht := trace_of_projAlg alg
  refine ⟨projAlg_image alg, conn.image _ continuous_square.continuousOn, ?_⟩
  intro y hy
  obtain ⟨U,V,g,h,lift,hV,hyV,old,hc,left,immersion⟩ :=
    charts (leftTrace n n y) (trace_mem X ht hy).1
  have undo (t : HChartSpace d) (tU : t ∈ U) :
      leftTrace n n (projPt (tensor (g t) (g t))) = projPt (g t) := by
    rw [projPt_tensor, leftTrace_matrixTensor _ _ (trace_projPt (lift.2.2 t tU).1)]
  have lands (t : HChartSpace d) (tU : t ∈ U) :
      projPt (tensor (g t) (g t)) ∈ image X :=
    ⟨projPt (g t), (lift.2.2 t tU).2, (projPt_tensor (g t) (g t)).symm⟩
  refine ⟨U, (leftTrace n n) ⁻¹' V, fun t => tensor (g t) (g t), h ∘ leftTrace n n,
    ?_, hV.preimage W863SegreProduct.continuous_leftTrace, hyV, ?_, ?_, ?_, ?_⟩
  · refine ⟨lift.1, ?_, fun t tU =>
      ⟨tensor_ne_zero (lift.2.2 t tU).1 (lift.2.2 t tU).1, lands t tU⟩⟩
    intro t tU
    exact (differentiableAt_squareLift ((lift.2.1 t tU).differentiableAt
      (lift.1.mem_nhds tU))).differentiableWithinAt
  · ext M
    constructor
    · rintro ⟨t,tU,rfl⟩
      have htV : projPt (g t) ∈ X ∩ V := by
        rw [← old]
        exact ⟨t,tU,rfl⟩
      refine ⟨lands t tU, ?_⟩
      change leftTrace n n (projPt (tensor (g t) (g t))) ∈ V
      rw [undo t tU]
      exact htV.2
    · rintro ⟨hM,hV'⟩
      have good : leftTrace n n M ∈ (fun t => projPt (g t)) '' U := by
        rw [old]
        exact ⟨(trace_mem X ht hM).1, hV'⟩
      obtain ⟨t,tU,eqn⟩ := good
      refine ⟨t,tU,?_⟩
      change projPt (tensor (g t) (g t)) = M
      change projPt (g t) = leftTrace n n M at eqn
      rw [projPt_tensor, eqn]
      exact (trace_mem X ht hM).2
  · apply hc.comp W863SegreProduct.continuous_leftTrace.continuousOn
    exact fun M hM => ⟨(trace_mem X ht hM.1).1, hM.2⟩
  · intro t tU
    change h (leftTrace n n (projPt (tensor (g t) (g t)))) = t
    rw [undo t tU]
    exact left t tU
  · exact fun t tU => injective_square_fderiv lift t tU (immersion t tU)

end W863Veronese
