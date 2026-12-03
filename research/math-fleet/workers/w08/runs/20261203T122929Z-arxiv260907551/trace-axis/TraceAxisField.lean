import TraceAxisAlgebra
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

namespace MidpointRigidity.TraceAxis

open Filter
open scoped InnerProductSpace Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A Hessian symmetric in its two inputs, whose values are skew-adjoint
in the final two slots after taking the inner product, vanishes. -/
theorem killing_hessian_eq_zero (H : V →L[ℝ] V →L[ℝ] V)
    (hsym : ∀ u v, H u v = H v u)
    (hskew : ∀ u v w, ⟪H u v, w⟫_ℝ = -⟪H u w, v⟫_ℝ) : H = 0 := by
  ext u v
  apply ext_inner_right ℝ
  intro w
  change ⟪H u v, w⟫_ℝ = ⟪(0 : V), w⟫_ℝ
  rw [inner_zero_left]
  have h : ⟪H u v, w⟫_ℝ = -⟪H u v, w⟫_ℝ := calc
    ⟪H u v, w⟫_ℝ = ⟪H v u, w⟫_ℝ := by rw [hsym u v]
    _ = -⟪H v w, u⟫_ℝ := hskew v u w
    _ = -⟪H w v, u⟫_ℝ := by rw [hsym v w]
    _ = ⟪H w u, v⟫_ℝ := neg_eq_iff_add_eq_zero.mpr (by linarith [hskew w v u])
    _ = ⟪H u w, v⟫_ℝ := by rw [hsym w u]
    _ = -⟪H u v, w⟫_ℝ := hskew u w v
  linarith

/-- A locally skew-adjoint derivative has zero Hessian at every point
where its first derivative is differentiable and its Hessian is symmetric. -/
theorem killing_hessian_at (a : V → V) (x : V)
    (dA : DifferentiableAt ℝ (fderiv ℝ a) x) (hsym : IsSymmSndFDerivAt ℝ a x)
    (skew : ∀ᶠ z in 𝓝 x, ∀ u v, ⟪fderiv ℝ a z u, v⟫_ℝ = -⟪u, fderiv ℝ a z v⟫_ℝ) :
    fderiv ℝ (fderiv ℝ a) x = 0 := by
  apply killing_hessian_eq_zero _ hsym
  intro u v w
  let A := fderiv ℝ a
  have dEval (v : V) : DifferentiableAt ℝ (fun z => A z v) x :=
    dA.clm_apply (differentiableAt_const v)
  have dPair (v w : V) : DifferentiableAt ℝ (fun z => ⟪A z v, w⟫_ℝ) x :=
    (dEval v).inner ℝ (differentiableAt_const w)
  have derivPair (v w : V) :
      fderiv ℝ (fun z => ⟪A z v, w⟫_ℝ) x u = ⟪fderiv ℝ A x u v, w⟫_ℝ := by
    rw [fderiv_inner_apply ℝ (dEval v) (differentiableAt_const w)]
    rw [fderiv_clm_apply dA (differentiableAt_const v)]
    simp [A]
  have ev : (fun z => ⟪A z v, w⟫_ℝ + ⟪A z w, v⟫_ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [skew] with z hz
    rw [show ⟪A z v, w⟫_ℝ = -⟪v, A z w⟫_ℝ from hz v w, real_inner_comm v (A z w), neg_add_cancel]
  have e := congrArg (fun L : V →L[ℝ] ℝ => L u) ev.fderiv_eq
  change (fderiv ℝ (fun z => ⟪A z v, w⟫_ℝ + ⟪A z w, v⟫_ℝ) x) u =
    (fderiv ℝ (fun _ : V => (0 : ℝ)) x) u at e
  rw [fderiv_fun_add (dPair v w) (dPair w v), add_apply,
    derivPair v w, derivPair w v] at e
  simpa [eq_neg_iff_add_eq_zero] using e

/-- On a connected open domain the all-direction trace-axis obstruction
forces the axis field to be constant. This assumes only two derivatives. -/
theorem axis_field_const_of_vanishing {Ω : Set V} {a : V → V}
    (ho : IsOpen Ω) (hc : IsPreconnected Ω) (ha : ContDiffOn ℝ 2 a Ω)
    (vanish : ∀ x ∈ Ω, ∀ h, obstruction (a x) (fderiv ℝ a x) h = 0) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, a x = a y := by
  let A := fderiv ℝ a
  have hda (x : V) (hx : x ∈ Ω) : DifferentiableAt ℝ a x :=
    ((ha x hx).contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
  have info (x : V) (hx : x ∈ Ω) (hne : a x ≠ 0) :
      A x (a x) = 0 ∧ ∀ u v, ⟪A x u, v⟫_ℝ = -⟪u, A x v⟫_ℝ :=
    annihilates_axis_and_skew (a x) (A x) hne (vanish x hx)
  have dNorm : Ω.EqOn (fderiv ℝ (fun x => ⟪a x, a x⟫_ℝ)) 0 := by
    intro x hx
    ext v
    change fderiv ℝ (fun x => ⟪a x, a x⟫_ℝ) x v = 0
    rw [fderiv_inner_apply ℝ (hda x hx) (hda x hx)]
    by_cases hz : a x = 0
    · simp [hz]
    · obtain ⟨hax, hsk⟩ := info x hx hz
      have b := hsk (a x) v
      rw [hax, inner_zero_left] at b
      rw [real_inner_comm (a x) (fderiv ℝ a x v)]
      change ⟪a x, A x v⟫_ℝ + ⟪a x, A x v⟫_ℝ = 0
      linarith
  by_cases hzero : ∃ x ∈ Ω, a x = 0
  · obtain ⟨x, hx, hz⟩ := hzero
    have allzero (y : V) (hy : y ∈ Ω) : a y = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      have en := ho.is_const_of_fderiv_eq_zero hc
        ((ha.differentiableOn (by decide)).inner ℝ (ha.differentiableOn (by decide))) dNorm hy hx
      simpa [hz] using en
    intro y hy z hz
    rw [allzero y hy, allzero z hz]
  have nn (x : V) (hx : x ∈ Ω) : a x ≠ 0 := fun h => hzero ⟨x, hx, h⟩
  suffices hzeroDeriv : Ω.EqOn (fderiv ℝ a) 0 by
    intro x hx y hy
    exact ho.is_const_of_fderiv_eq_zero hc (ha.differentiableOn (by decide)) hzeroDeriv hx hy
  intro x hx
  ext v
  have hs := (ha x hx).contDiffAt (ho.mem_nhds hx)
  have dA : DifferentiableAt ℝ A x :=
    (hs.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hH : fderiv ℝ A x = 0 := by
    apply killing_hessian_at a x dA (hs.isSymmSndFDerivAt (by simp))
    filter_upwards [ho.mem_nhds hx] with z hz
    exact (info z hz (nn z hz)).2
  have ev : (fun z => A z (a z)) =ᶠ[𝓝 x] (fun _ => (0 : V)) := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact (info z hz (nn z hz)).1
  have comp := congrArg (fun L : V →L[ℝ] V => L v) ev.fderiv_eq
  change fderiv ℝ (fun z => A z (a z)) x v = fderiv ℝ (fun _ => (0 : V)) x v at comp
  rw [fderiv_clm_apply dA (hda x hx), hH] at comp
  have sq : A x (A x v) = 0 := by simpa [A] using comp
  have sk := (info x hx (nn x hx)).2 (A x v) v
  rw [sq, inner_zero_left] at sk
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by simpa using sk.symm)

end MidpointRigidity.TraceAxis
