import W863SmoothChartLift
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Nullstellensatz

/-! Tangent directions of a registered homogeneous chart in the punctured affine cone. -/
namespace W863LiftTangent

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open Filter
open scoped Topology

abbrev Coord (n : ℕ) := Fin (n + 1) → ℂ

/-- All polynomial relations on all nonzero representatives of the registered set. -/
noncomputable def coneIdeal {n : ℕ} (X : Set (HSpace n)) : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ {z : Coord n | z ≠ 0 ∧ projPt z ∈ X}

/-- The common kernel of the complex differentials of the actual vanishing ideal. -/
noncomputable def coneTangent {n : ℕ} (X : Set (HSpace n)) (z : Coord n) :
    Submodule ℂ (Coord n) :=
  ⨅ f : coneIdeal X, (fderiv ℂ (fun w : Coord n => MvPolynomial.eval w f.val) z).toLinearMap.ker

private theorem eval_diff {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ) :
    Differentiable ℂ (fun w : Coord n => MvPolynomial.eval w p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using
      (differentiable_const (c := c) : Differentiable ℂ (fun _ : Coord n => c))
  | add p q hp hq =>
      have h : Differentiable ℂ (fun w : Coord n => MvPolynomial.eval w p + MvPolynomial.eval w q) :=
        hp.fun_add hq
      simpa only [map_add] using h
  | mul_X p i hp =>
      have hi : Differentiable ℂ (fun w : Coord n => w i) :=
        differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (n + 1) => ℂ) i
      have h : Differentiable ℂ (fun w : Coord n => MvPolynomial.eval w p * w i) :=
        hp.fun_mul hi
      simpa only [map_mul, MvPolynomial.eval_X] using h

private theorem kill_germ {𝕜 A B C : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup C] [NormedSpace 𝕜 C] {g : A → B} {f : B → C} {u : A}
    {D : A →L[𝕜] B} {k : C} (dg : HasFDerivAt g D u) (df : DifferentiableAt 𝕜 f (g u))
    (same : f ∘ g =ᶠ[𝓝 u] fun _ => k) (v : A) : fderiv 𝕜 f (g u) (D v) = 0 := by
  have eqn := ((df.hasFDerivAt.comp u dg).congr_of_eventuallyEq same.symm).fderiv
  have ev := congrArg (fun L : A →L[𝕜] C => L v) eqn.symm
  simpa only [ContinuousLinearMap.comp_apply, fderiv_const_apply, zero_apply]
    using ev

private theorem proj_scaled {n : ℕ} {z : Coord n} (hz : z ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    projPt (c • z) = projPt z :=
  (projPt_eq_iff (smul_ne_zero hc hz) hz).mpr ⟨c, hc, fun _ => rfl⟩

/-- The real differential of the projector kills the entire complex scaling line. -/
theorem projector_radial {n : ℕ} {z : Coord n} (hz : z ≠ 0) (a : ℂ) :
    fderiv ℝ (projPt (n := n)) z (a • z) = 0 := by
  let L := (ContinuousLinearMap.toSpanSingleton ℂ z).restrictScalars ℝ
  have one : L 1 = z := one_smul ℂ z
  have diff : DifferentiableAt ℝ (projPt (n := n)) (L 1) := by
    rw [one]
    exact (W863SmoothChartLift.contDiffAt_projPt hz 1).differentiableAt one_ne_zero
  have same : projPt ∘ L =ᶠ[𝓝 (1 : ℂ)] fun _ => projPt z := by
    filter_upwards [continuousAt_id.eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0)] with c hc
    exact proj_scaled hz hc
  have out := kill_germ L.hasFDerivAt diff same a
  rw [one] at out
  exact out

/-- Add the radial direction to the complex differential of the chosen homogeneous lift. -/
noncomputable def chartPlane {n d : ℕ} (g : HChartSpace d → Coord n) (u : HChartSpace d) :
    (ℂ × HChartSpace d) →ₗ[ℂ] Coord n :=
  (ContinuousLinearMap.toSpanSingleton ℂ (g u)).toLinearMap.coprod (fderiv ℂ g u).toLinearMap

theorem chartPlane_apply {n d : ℕ} (g : HChartSpace d → Coord n) (u : HChartSpace d)
    (p : ℂ × HChartSpace d) : chartPlane g u p = p.1 • g u + fderiv ℂ g u p.2 := rfl

theorem chartPlane_injective {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → Coord n} (hg : HolLiftInto X U g) {u : HChartSpace d} (hu : u ∈ U)
    (imm : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)) :
    Function.Injective (chartPlane g u) := by
  have nz := (hg.2.2 u hu).1
  have dg := (hg.2.1.differentiableAt (hg.1.mem_nhds hu)).hasFDerivAt
  have dp := (W863SmoothChartLift.contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  have chain := (dp.hasFDerivAt.comp u (dg.restrictScalars ℝ)).fderiv
  intro p q h
  simp only [chartPlane_apply] at h
  have e := congrArg (fderiv ℝ (projPt (n := n)) (g u)) h
  simp only [map_add, projector_radial nz, zero_add] at e
  have ep := congrArg (fun L : HChartSpace d →L[ℝ] HSpace n => L p.2) chain
  have eq := congrArg (fun L : HChartSpace d →L[ℝ] HSpace n => L q.2) chain
  change (fderiv ℝ (fun t => projPt (g t)) u) p.2 =
    (fderiv ℝ (projPt (n := n)) (g u)) ((fderiv ℂ g u) p.2) at ep
  change (fderiv ℝ (fun t => projPt (g t)) u) q.2 =
    (fderiv ℝ (projPt (n := n)) (g u)) ((fderiv ℂ g u) q.2) at eq
  have v : p.2 = q.2 := imm (ep.trans (e.trans eq.symm))
  have s : p.1 • g u = q.1 • g u := add_right_cancel (by simpa only [v] using h)
  have zero : (p.1 - q.1) • g u = 0 := by rw [sub_smul, s, sub_self]
  exact Prod.ext (sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right nz)) v

theorem chartPlane_le {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → Coord n} (hg : HolLiftInto X U g) {u : HChartSpace d} (hu : u ∈ U) :
    (chartPlane g u).range ≤ coneTangent X (g u) := by
  rintro _ ⟨p, rfl⟩
  apply (Submodule.mem_iInf _).mpr
  intro f
  let evalF := fun w : Coord n => MvPolynomial.eval w f.val
  have vanishes (z : Coord n) (hz : z ≠ 0) (hx : projPt z ∈ X) : evalF z = 0 :=
    (MvPolynomial.mem_vanishingIdeal_iff.mp f.property) z ⟨hz, hx⟩
  obtain ⟨nz, hx⟩ := hg.2.2 u hu
  have diff : Differentiable ℂ evalF := eval_diff f.val
  have dg := (hg.2.1.differentiableAt (hg.1.mem_nhds hu)).hasFDerivAt
  have along : evalF ∘ g =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hg.1.mem_nhds hu] with y hy
    exact vanishes (g y) (hg.2.2 y hy).1 (hg.2.2 y hy).2
  have chart := kill_germ dg (diff (g u)) along p.2
  let L := ContinuousLinearMap.toSpanSingleton ℂ (g u)
  have one : L 1 = g u := one_smul ℂ (g u)
  have radial : evalF ∘ L =ᶠ[𝓝 (1 : ℂ)] fun _ => 0 := by
    filter_upwards [continuousAt_id.eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0)] with a ha
    exact vanishes (a • g u) (smul_ne_zero ha nz) ((proj_scaled nz ha).symm ▸ hx)
  have ray := kill_germ L.hasFDerivAt (diff (L 1)) radial p.1
  rw [one] at ray
  change fderiv ℂ evalF (g u) (p.1 • g u + fderiv ℂ g u p.2) = 0
  change fderiv ℂ evalF (g u) (p.1 • g u) = 0 at ray
  rw [map_add, ray, chart, add_zero]

/-- Nonzero, constant rescaling preserves a registered lift and its entire projector map. -/
theorem scale_lift {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {g : HChartSpace d → Coord n} (hg : HolLiftInto X U g) {a : ℂ} (ha : a ≠ 0) :
    HolLiftInto X U (fun t => a • g t) ∧
      (fun t => projPt (a • g t)) = (fun t => projPt (g t)) := by
  have same (t : HChartSpace d) : projPt (a • g t) = projPt (g t) := by
    by_cases nz : g t = 0
    · simp only [nz, smul_zero]
    · exact proj_scaled nz ha
  refine ⟨⟨hg.1, hg.2.1.const_smul a, ?_⟩, funext same⟩
  intro t ht
  exact ⟨smul_ne_zero ha (hg.2.2 t ht).1, (same t).symm ▸ (hg.2.2 t ht).2⟩

/-- At every nonzero lift, the common kernel for the cone's vanishing ideal contains
a complex (d+1)-plane. The rescaled chart takes the specified value exactly. -/
theorem exists_plane_at {n d : ℕ} {X : Set (HSpace n)} (smooth : SmoothProj n d X)
    {z : Coord n} (nz : z ≠ 0) (hx : projPt z ∈ X) :
    ∃ T : Submodule ℂ (Coord n), Module.finrank ℂ T = d + 1 ∧ T ≤ coneTangent X z := by
  obtain ⟨U, V, g, _, hg, _, hxV, image, _, _, immersed⟩ := smooth.2.2 (projPt z) hx
  have covered : projPt z ∈ (fun t => projPt (g t)) '' U :=
    image.symm ▸ (show projPt z ∈ X ∩ V from ⟨hx, hxV⟩)
  obtain ⟨u, hu, e⟩ := covered
  obtain ⟨a, ha, aligned⟩ := (projPt_eq_iff nz (hg.2.2 u hu).1).mp e.symm
  have rep : a • g u = z := (show z = a • g u from funext aligned).symm
  obtain ⟨scaled, same⟩ := scale_lift hg ha
  have injective : Function.Injective (fderiv ℝ (fun t => projPt (a • g t)) u) := by
    rw [same]
    exact immersed u hu
  refine ⟨(chartPlane (fun t => a • g t) u).range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (chartPlane_injective scaled hu injective)]
    simp only [HChartSpace, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun,
      Nat.add_comm 1]
  · simpa only [rep] using chartPlane_le scaled hu

theorem exists_plane {n d : ℕ} {X : Set (HSpace n)} (smooth : SmoothProj n d X)
    {x : HSpace n} (hx : x ∈ X) :
    ∃ z : Coord n, z ≠ 0 ∧ projPt z = x ∧ ∃ T : Submodule ℂ (Coord n),
      Module.finrank ℂ T = d + 1 ∧ T ≤ coneTangent X z := by
  obtain ⟨_, _, describes⟩ := smooth.1
  obtain ⟨z, nz, e, _⟩ := (describes x).mp hx
  exact ⟨z, nz, e, exists_plane_at smooth nz (e.symm ▸ hx)⟩

/-- Squaring a polynomial keeps its zero locus and destroys its differential there. -/
theorem squared_equation {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℂ) (z : Coord n) :
    (MvPolynomial.eval z (p ^ 2) = 0 ↔ MvPolynomial.eval z p = 0) ∧
    (MvPolynomial.eval z p = 0 →
      fderiv ℂ (fun w : Coord n => MvPolynomial.eval w (p ^ 2)) z = 0) := by
  constructor
  · rw [map_pow, sq_eq_zero_iff]
  · intro hp
    have same : (fun w : Coord n => MvPolynomial.eval w (p ^ 2)) =
        (fun w : Coord n => MvPolynomial.eval w p * MvPolynomial.eval w p) := by
      funext w
      rw [map_pow, pow_two]
    rw [same, fderiv_fun_mul (eval_diff p z) (eval_diff p z)]
    rw [hp]
    exact (congrArg₂ (fun a b : Coord n →L[ℂ] ℂ => a + b)
      (zero_smul ℂ (fderiv ℂ (fun w : Coord n => MvPolynomial.eval w p) z))
      (zero_smul ℂ (fderiv ℂ (fun w : Coord n => MvPolynomial.eval w p) z))).trans (zero_add _)

end W863LiftTangent
