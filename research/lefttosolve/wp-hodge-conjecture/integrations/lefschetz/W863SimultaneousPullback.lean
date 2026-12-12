import W863AffineFormGlue
import W863ChartClosedPullback
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Simultaneous affine chart constraints and the local pullback identity.
No choice of a distinguished chart at each ambient point is required. -/
namespace W863SimultaneousPullback

open OMA.S_wp_hodge_conjecture W863ProjectiveAtlas
open Set Filter
open scoped Topology Manifold ContDiff

variable {A E F I : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All affine equalities active at a point can be imposed at once. Their
intersection is convex, even for an infinite index set. -/
theorem extend_family {C : Set A} (closed : IsClosed C)
    (L : I → E →ₗ[ℝ] F) (b : I → F) (active : A → I → Prop)
    (inside : ∀ x i, active x i → x ∈ C)
    (loc : ∀ x : C, ∃ U ∈ 𝓝 (x : A), ∃ g : A → E,
      ContDiffOn ℝ ∞ g U ∧
        ∀ y ∈ U, ∀ i, active y i → L i (g y) = b i) :
    ∃ g : A → E, ContDiff ℝ ∞ g ∧
      ∀ x i, active x i → L i (g x) = b i := by
  let T (x : A) : Set E := {v | ∀ i, active x i → L i v = b i}
  have cv (x : A) : Convex ℝ (T x) := by
    intro u hu v hv a c ha hc hac
    change ∀ i, active x i → L i u = b i at hu
    change ∀ i, active x i → L i v = b i at hv
    change ∀ i, active x i → L i (a • u + c • v) = b i
    intro i hi
    rw [map_add, map_smul, map_smul, hu i hi, hv i hi, ← add_smul, hac, one_smul]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, A) (n := ⊤) cv (by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, h, hd, he⟩ := loc ⟨x, hx⟩
        exact ⟨U, hU, h, hd.contMDiffOn, he⟩
      · refine ⟨Cᶜ, closed.isOpen_compl.mem_nhds hx, fun _ => (0 : E),
          contMDiffOn_const, ?_⟩
        intro y hy
        change ∀ i, active y i → L i 0 = b i
        intro i hi
        exact False.elim (hy (inside y i hi)))
  exact ⟨g, g.contMDiff.contDiff, hg⟩

/-- A germ of an ambient inverse composed with a second chart is enough:
the derivative of the composition is the derivative of the transition. -/
theorem pullback_of_germ {P Q B : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {j : ℕ} (β : AmbientForm Q j) {g : P → B} {H : B → Q}
    {t : P → Q} {p : P}
    (hg : DifferentiableAt ℝ g p) (hH : DifferentiableAt ℝ H (g p))
    (agree : H ∘ g =ᶠ[𝓝 p] t) :
    ((β (H (g p))).compContinuousLinearMap (fderiv ℝ H (g p))).compContinuousLinearMap
        (fderiv ℝ g p) =
      (β (t p)).compContinuousLinearMap (fderiv ℝ t p) := by
  have value : H (g p) = t p := agree.eq_of_nhds
  have der : fderiv ℝ t p = (fderiv ℝ H (g p)).comp (fderiv ℝ g p) :=
    ((hH.hasFDerivAt.comp p hg.hasFDerivAt).congr_of_eventuallyEq agree.symm).fderiv
  ext v
  change β (H (g p)) (fun i => fderiv ℝ H (g p) (fderiv ℝ g p (v i))) =
    β (t p) (fun i => fderiv ℝ t p (v i))
  simp only [value, der, ContinuousLinearMap.comp_apply]

variable {n d j : ℕ} {X : Set (HSpace n)}

/-- Simultaneous affine gluing, in the actual chart types. Local solutions
must satisfy the pullback identity in every chart at every point of X in
their neighborhood. -/
theorem extend_chart_pullbacks (closed : IsClosed X)
    (β : Data d X → AmbientForm (HChartSpace d) j)
    (loc : ∀ x : X, ∃ U ∈ 𝓝 (x : HSpace n), ∃ α : AmbientForm (HSpace n) j,
      ContDiffOn ℝ ∞ α U ∧
        ∀ (c : Data d X) p, p ∈ c.U → c.geom p ∈ U →
          (α (c.geom p)).compContinuousLinearMap (fderiv ℝ c.geom p) = β c p) :
    ∃ form : AmbientForm (HSpace n) j, ContDiff ℝ ∞ form ∧
      ∀ (c : Data d X) p, p ∈ c.U →
        (form (c.geom p)).compContinuousLinearMap (fderiv ℝ c.geom p) = β c p := by
  let I := Data d X × HChartSpace d
  let L (i : I) : (HSpace n [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ]
      (HChartSpace d [⋀^Fin j]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ i.1.geom i.2)).toLinearMap
  let b (i : I) := β i.1 i.2
  let active (x : HSpace n) (i : I) := i.2 ∈ i.1.U ∧ i.1.geom i.2 = x
  have inside : ∀ x i, active x i → x ∈ X := by
    intro x i hi
    rw [← hi.2]
    exact (i.1.geom_mem hi.1).1
  obtain ⟨form, hs, he⟩ := extend_family closed L b active inside (by
    intro x
    obtain ⟨U, hU, α, hd, hα⟩ := loc x
    refine ⟨U, hU, α, hd, ?_⟩
    intro y hy i hi
    change (α y).compContinuousLinearMap (fderiv ℝ i.1.geom i.2) = β i.1 i.2
    rw [← hi.2]
    exact hα i.1 i.2 hi.1 (hi.2.symm ▸ hy))
  refine ⟨form, hs, ?_⟩
  intro c p hp
  exact he (c.geom p) (c,p) ⟨hp,rfl⟩

end W863SimultaneousPullback
