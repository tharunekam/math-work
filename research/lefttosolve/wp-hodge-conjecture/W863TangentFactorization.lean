import W863SimplexInterior
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The continuous inverse of a registered chart suffices to factor every local
derivative into its tangent space. Mathlib's inverse chain rule at a single
point avoids any regularity requirement on the chart inverse. -/

namespace W863TangentFactorization

open OMA.S_wp_hodge_conjecture
open Filter Set
open scoped Topology

section Linear

variable {A P E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A totalized derivative can be injective at a nondifferentiable point only
if the domain is subsingleton, in which case the function is constant. -/
theorem differentiableAt_of_injective_fderiv {f : P → E} {p : P}
    (inj : Function.Injective (fderiv ℝ f p)) : DifferentiableAt ℝ f p := by
  by_contra hn
  have hz := fderiv_zero_of_not_differentiableAt hn
  have unique (y : P) : y = p := inj (by simp only [hz, ContinuousLinearMap.zero_apply])
  have hc : f = fun _ => f p := funext fun y => congrArg f (unique y)
  apply hn
  rw [hc]
  exact differentiableAt_const _

/-- Given a continuous local lift through an immersion, recover an actual
linear factorization. Finite dimensionality is used only for the left inverse. -/
theorem factor [FiniteDimensional ℝ E] {f : P → E} {g : A → E} {v : A → P} {x : A}
    (inj : Function.Injective (fderiv ℝ f (v x)))
    (hv : ContinuousAt v x) (hg : DifferentiableAt ℝ g x)
    (he : f ∘ v =ᶠ[𝓝 x] g) :
    ∃ D : A →L[ℝ] P, fderiv ℝ g x = (fderiv ℝ f (v x)).comp D := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  have hf := (differentiableAt_of_injective_fderiv inj).hasFDerivAt
  have hD := hf.of_comp_of_leftInverse hv hg.hasFDerivAt he hL
  exact ⟨L.comp (fderiv ℝ g x), ((hf.comp x hD).congr_of_eventuallyEq he.symm).fderiv⟩

theorem range_le [FiniteDimensional ℝ E] {f : P → E} {g : A → E} {v : A → P} {x : A}
    (inj : Function.Injective (fderiv ℝ f (v x))) (hv : ContinuousAt v x)
    (hg : DifferentiableAt ℝ g x) (he : f ∘ v =ᶠ[𝓝 x] g) :
    (fderiv ℝ g x).toLinearMap.range ≤ (fderiv ℝ f (v x)).toLinearMap.range := by
  obtain ⟨D, hD⟩ := factor inj hv hg he
  rintro _ ⟨w, rfl⟩
  exact ⟨D w, congrArg (fun T : A →L[ℝ] E => T w) hD.symm⟩

end Linear

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Produce the actual registered complex chart and the real derivative factor. -/
theorem chart_factor {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {G : A → HSpace n} {x : A} (hG : DifferentiableAt ℝ G x)
    (inside : ∀ᶠ y in 𝓝 x, G y ∈ X) :
    ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (n+1) → ℂ) (p : HChartSpace d),
      HolLiftInto X U z ∧ p ∈ U ∧ projPt (z p) = G x ∧
      ∃ D : A →L[ℝ] HChartSpace d,
        fderiv ℝ G x = (fderiv ℝ (fun t => projPt (z t)) p).comp D := by
  obtain ⟨U, V, z, h, hlift, hopen, hx, himage, hcont, hleft, hinj⟩ :=
    hX.2.2 (G x) inside.self_of_nhds
  let f := fun t => projPt (z t)
  let v := h ∘ G
  have here : ∀ᶠ y in 𝓝 x, G y ∈ X ∩ V :=
    inside.and (hG.continuousAt (hopen.mem_nhds hx))
  have local_section (y : HSpace n) (hy : y ∈ X ∩ V) : h y ∈ U ∧ f (h y) = y := by
    rw [← himage] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [hleft t ht]
    exact ⟨ht, rfl⟩
  have cv : ContinuousAt v x :=
    (hcont _ here.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hG.continuousAt, here⟩)
  have local_eq : f ∘ v =ᶠ[𝓝 x] G := here.mono fun y hy => (local_section _ hy).2
  obtain ⟨hp, he⟩ := local_section _ here.self_of_nhds
  exact ⟨U, z, v x, hlift, hp, he, factor (hinj _ hp) cv hG local_eq⟩

/-- The tangent closedness in OffDiagonalTest applies to every local smooth
parametrization inside X, even when given independently of the chart. -/
theorem closed_on_param {n d k : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2*k)} (ht : OffDiagonalTest X d k ω)
    {G : A → HSpace n} {x : A} (hG : DifferentiableAt ℝ G x)
    (inside : ∀ᶠ y in 𝓝 x, G y ∈ X) (v : Fin (2*k+1) → A) :
    extDeriv ω (G x) (fun i => fderiv ℝ G x (v i)) = 0 := by
  obtain ⟨U, z, p, hlift, hp, he, D, hD⟩ := chart_factor hX hG inside
  obtain ⟨a, b, _, _, test⟩ := ht.2
  rw [hD, ← he]
  exact (test U z hlift p hp).1 (fun i => D (v i))

/-- Apply chart closedness at every interior point of an affine simplex
extension using only the registered simplex support hypothesis. -/
theorem closed_on_simplex {n d k j : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X)
    {ω : AmbientForm (HSpace n) (2*k)} (ht : OffDiagonalTest X d k ω)
    (s : Simplex j (HSpace n)) (hs : ∀ t, s t ∈ X)
    (G : Param j → HSpace n) (hG : ∀ t, G (W863SimplexInterior.affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j))
    (hd : DifferentiableAt ℝ G u) (v : Fin (2*k+1) → Param j) :
    extDeriv ω (G u) (fun i => fderiv ℝ G u (v i)) = 0 := by
  refine closed_on_param hX ht hd ?_ v
  filter_upwards [mem_interior_iff_mem_nhds.mp hu] with y hy
  have he := hG (W863SimplexInterior.bary y hy)
  rw [W863SimplexInterior.affine_bary] at he
  rw [he]
  apply hs

end W863TangentFactorization
