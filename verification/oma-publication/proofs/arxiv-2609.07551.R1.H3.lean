import OMAReductions.R_arxiv_2609_07551_R1
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant Geodesic)
namespace MidpointCatalogBridge.RawFactor

variable {d : ℕ}
variable (V : Submodule ℝ (Space d))

def coordinates := (stdOrthonormalBasis ℝ V).repr

def inclusion : (Space (Module.finrank ℝ V)) →L[ℝ] (Space d) :=
  V.subtypeL.comp (coordinates V).symm.toContinuousLinearEquiv.toContinuousLinearMap

def projection : (Space d) →L[ℝ] (Space (Module.finrank ℝ V)) :=
  (coordinates V).toContinuousLinearEquiv.toContinuousLinearMap.comp V.orthogonalProjectionOnto

theorem projection_inclusion (v : (Space (Module.finrank ℝ V))) : projection V (inclusion V v)=v := by
  change (coordinates V) (V.orthogonalProjectionOnto ((coordinates V).symm v : V))=v
  rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,LinearIsometryEquiv.apply_symm_apply]

theorem inclusion_projection (x : (Space d)) : inclusion V (projection V x)=V.starProjection x := by
  exact congrArg ((↑) : V → (Space d)) ((coordinates V).symm_apply_apply (V.orthogonalProjectionOnto x))

theorem inclusion_norm (v : (Space (Module.finrank ℝ V))) : ‖inclusion V v‖=‖v‖ := (coordinates V).symm.norm_map v

theorem projection_norm (v : (Space d)) : ‖projection V v‖≤‖v‖ := by
  change ‖(coordinates V) (V.orthogonalProjectionOnto v)‖≤‖v‖
  rw [LinearIsometryEquiv.norm_map]
  exact V.norm_orthogonalProjectionOnto_apply_le v

theorem projection_inner (x : (Space d)) (v : (Space (Module.finrank ℝ V))) : ⟪projection V x,v⟫_ℝ =⟪x,inclusion V v⟫_ℝ := by
  change ⟪(coordinates V) (V.orthogonalProjectionOnto x),v⟫_ℝ =_
  rw [LinearIsometryEquiv.inner_map_eq_flip]
  exact V.inner_orthogonalProjectionOnto_eq_of_mem_right _ _

theorem projection_zero_of_orthogonal {x : (Space d)} (hx : x ∈ Vᗮ) : projection V x=0 := by
  change (coordinates V) (V.orthogonalProjectionOnto x)=0
  rw [V.orthogonalProjectionOnto_apply_of_mem_orthogonal hx,map_zero]


private abbrev NormedCLM (E F : Type*)
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] := E →L[ℝ] F

private theorem map_eq_of_sub_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (A : NormedCLM E F) (x y : E) (hz : A (x - y) = 0) : A x = A y :=
  sub_eq_zero.mp ((A.map_sub x y).symm.trans hz)

private def normedContinuousLinearMap
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] F) : NormedCLM E F :=
  ⟨L, L.continuous_of_finiteDimensional⟩

private def restrictBilinear (c : ConnectionTensor d) : ConnectionTensor (Module.finrank ℝ V) :=
  normedContinuousLinearMap
    (E := Space (Module.finrank ℝ V))
    (F := Space (Module.finrank ℝ V) →L[ℝ] Space (Module.finrank ℝ V))
    { toFun := fun a ↦ (projection V).comp ((c (inclusion V a)).comp (inclusion V))
      map_add' := by intro a b; ext v : 1; simp only [map_add, add_apply, ContinuousLinearMap.comp_apply]
      map_smul' := by intro a b; ext v : 1; simp only [map_smul, smul_apply, ContinuousLinearMap.comp_apply, RingHom.id_apply] }

private def restriction : NormedCLM (ConnectionTensor d) (ConnectionTensor (Module.finrank ℝ V)) := by
  let L : ConnectionTensor d →ₗ[ℝ] ConnectionTensor (Module.finrank ℝ V) :=
    { toFun := restrictBilinear V
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦
        map_add (projection V) (a (inclusion V x) (inclusion V y)) (b (inclusion V x) (inclusion V y))
      map_smul' := fun r a ↦ ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦
        map_smul (projection V) r (a (inclusion V x) (inclusion V y)) }
  exact normedContinuousLinearMap
    (E := ConnectionTensor d) (F := ConnectionTensor (Module.finrank ℝ V)) L

private theorem restriction_product (c : ConnectionTensor d) (a b : Space (Module.finrank ℝ V)) :
    (restriction V c) a b = projection V (c (inclusion V a) (inclusion V b)) := rfl

private theorem swap {c : ConnectionTensor d} (sym : CubicSymmetric c) (u v : Space d) :
    c u v = c v u := ext_inner_right ℝ (fun w ↦ (sym u v w).1)

private theorem cyclic {c : ConnectionTensor d} (sym : CubicSymmetric c) (u v w : Space d) :
    ⟪c u v,w⟫_ℝ = ⟪c w u,v⟫_ℝ := (sym u v w).2.trans (sym u w v).1

private def entry (u v w : Space d) : NormedCLM (ConnectionTensor d) ℝ :=
  normedContinuousLinearMap (E := ConnectionTensor d) (F := ℝ)
    { toFun := fun (c : ConnectionTensor d) ↦ ⟪c u v, w⟫_ℝ
      map_add' := by
        intro c b
        change ⟪c u v + b u v, w⟫_ℝ = ⟪c u v, w⟫_ℝ + ⟪b u v, w⟫_ℝ
        exact inner_add_left _ _ _
      map_smul' := by intro r c; simp [real_inner_smul_left] }

private theorem derivative_symmetric {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    {p : Space d} (near : Ω ∈ 𝓝 p) (smooth : ContDiffOn ℝ ∞ B Ω)
    (sym : ∀ x ∈ Ω, CubicSymmetric (B x)) (v : Space d) : CubicSymmetric (fderiv ℝ B p v) := by
  have hd := ((smooth.contDiffAt near).differentiableAt (by simp)).hasFDerivAt
  have comparison (L R : NormedCLM (ConnectionTensor d) ℝ)
      (eq : ∀ x ∈ Ω, L (B x) = R (B x)) : L (fderiv ℝ B p v) = R (fderiv ℝ B p v) := by
    have germ : R ∘ B =ᶠ[𝓝 p] L ∘ B :=
      (show ∀ᶠ x in 𝓝 p, x ∈ Ω from near).mono fun x hx ↦ (eq x hx).symm
    have dl := (L.hasFDerivAt.comp p hd).congr_of_eventuallyEq germ
    exact DFunLike.congr_fun (dl.unique (R.hasFDerivAt.comp p hd)) v
  intro u w z
  exact ⟨comparison (entry u w z) (entry w u z) (fun x hx ↦ (sym x hx u w z).1),
    comparison (entry u w z) (entry u z w) (fun x hx ↦ (sym x hx u w z).2)⟩

variable (D : Submodule ℝ (Space d))
theorem residual_mem (v : (Space d)) : v-inclusion Dᗮ (projection Dᗮ v) ∈ D := by
  rw [inclusion_projection]
  have h := Dᗮ.sub_starProjection_mem_orthogonal v
  rwa [D.orthogonal_orthogonal] at h


private theorem project_product {c : ConnectionTensor d} (sym : CubicSymmetric c)
    (ideal : ∀ a ∈ D, ∀ b, c a b ∈ D) (v w : Space d) :
    projection Dᗮ (c v w) = (restriction Dᗮ c) (projection Dᗮ v) (projection Dᗮ w) := by
  let I := inclusion Dᗮ
  let P := projection Dᗮ
  have left (a b : Space d) : P (c a b) = P (c (I (P a)) b) := by
    let m := a-I (P a)
    have hz : P (c m b) = 0 := projection_zero_of_orthogonal Dᗮ
      (D.orthogonal_orthogonal.symm ▸ ideal m (residual_mem D a) b)
    calc
      _ = P (c (m+I (P a)) b) := by dsimp [m]; rw [sub_add_cancel]
      _ = _ := by rw [map_add, ContinuousLinearMap.add_apply, map_add, hz, zero_add]
  rw [restriction_product]
  exact (left v w).trans ((congrArg P (swap sym (I (P v)) w)).trans
    ((left w (I (P v))).trans (congrArg P (swap sym _ _))))

private theorem zero_of_restriction {j : ConnectionTensor d} (sym : CubicSymmetric j)
    (slots : ∀ a ∈ D, ∀ b, j a b = 0) (hr : restriction Dᗮ j = 0) : j = 0 := by
  have perp (v w : Space d) : j v w ∈ Dᗮ := by
    rw [Submodule.mem_orthogonal]
    intro a ha
    rw [real_inner_comm, cyclic sym, slots a ha, inner_zero_left]
  ext v w : 2
  change j v w = 0
  have h := project_product D sym (fun a ha b ↦ (slots a ha b).symm ▸ D.zero_mem) v w
  rw [hr] at h
  change projection Dᗮ (j v w) = 0 at h
  have he := congrArg (inclusion Dᗮ) h
  rw [inclusion_projection, map_zero] at he
  exact ((Dᗮ.starProjection_eq_self_iff.mpr (perp v w)).symm).trans he

def liftPoint (p : (Space d)) (a : (Space (Module.finrank ℝ Dᗮ))) := p+inclusion Dᗮ a

def field (C : (Space d) → ConnectionTensor d) (p : (Space d)) (a : (Space (Module.finrank ℝ Dᗮ))) := restriction Dᗮ (C (liftPoint D p a))

theorem lift_dist (p : (Space d)) (a b : (Space (Module.finrank ℝ Dᗮ))) : dist (liftPoint D p a) (liftPoint D p b)=dist a b := by
  simp only [liftPoint,dist_eq_norm,add_sub_add_left_eq_sub,← map_sub,inclusion_norm]

theorem lift_mem {p : (Space d)} {a : (Space (Module.finrank ℝ Dᗮ))} {r : ℝ} (ha : a ∈ ball 0 r) : liftPoint D p a ∈ ball p r := by
  simpa only [liftPoint,mem_ball,dist_eq_norm,add_sub_cancel_left,inclusion_norm,sub_zero] using ha

theorem smooth_field {p : (Space d)} {r : ℝ} {C : (Space d) → ConnectionTensor d} (hC : ContDiffOn ℝ ∞ C (ball p r)) :
    ContDiffOn ℝ ∞ (field D C p) (ball 0 r) :=
  (restriction Dᗮ).contDiff.comp_contDiffOn (hC.comp ((contDiff_const.add (inclusion Dᗮ).contDiff).contDiffOn) (fun _ h ↦ lift_mem D h))

private theorem restricted_derivative_of_constant
    {U E F G : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (I : NormedCLM U E) (R : NormedCLM F G) (C : E → F) (p : E) (c : G)
    (smooth : DifferentiableAt ℝ C p)
    (flat : (fun a : U ↦ R (C (p + I a))) =ᶠ[𝓝 0] fun _ ↦ c) :
    ∀ a : U, R (fderiv ℝ C p (I a)) = 0 := by
  have center : p + I (0 : U) = p := by rw [map_zero, add_zero]
  have liftDeriv : HasFDerivAt (fun a : U ↦ p + I a) I 0 := I.hasFDerivAt.const_add p
  have composed : HasFDerivAt (R ∘ C) (R.comp (fderiv ℝ C p)) (p + I (0 : U)) := by
    rw [center]
    exact R.hasFDerivAt.comp p smooth.hasFDerivAt
  have derivative : HasFDerivAt (fun a : U ↦ R (C (p + I a)))
      ((R.comp (fderiv ℝ C p)).comp I) (0 : U) := by
    change HasFDerivAt ((R ∘ C) ∘ (fun a : U ↦ p + I a))
      ((R.comp (fderiv ℝ C p)).comp I) (0 : U)
    exact HasFDerivAt.comp (f := fun a : U ↦ p + I a) (f' := I)
      (g := R ∘ C) (g' := R.comp (fderiv ℝ C p)) (x := (0 : U)) composed liftDeriv
  have eq := derivative.unique ((hasFDerivAt_const c (0 : U)).congr_of_eventuallyEq flat)
  exact fun a ↦ DFunLike.congr_fun eq a

private theorem stationary_linear_factor
    (J : NormedCLM (Space d) (ConnectionTensor d))
    (sym : ∀ v, CubicSymmetric (J v))
    (zeroDir : ∀ z ∈ D, J z = 0)
    (slots : ∀ z ∈ D, ∀ l w, (J l) z w = 0)
    (flat : ∀ a : Space (Module.finrank ℝ Dᗮ), restriction Dᗮ (J (inclusion Dᗮ a)) = 0) :
    J = 0 := by
  ext v : 1
  apply zero_of_restriction D (sym v) (fun a ha b ↦ slots a ha v b)
  have zeroResidual : J (v - inclusion Dᗮ (projection Dᗮ v)) = 0 :=
    zeroDir _ (residual_mem D v)
  have same := map_eq_of_sub_zero (E := Space d) (F := ConnectionTensor d) J v
    (inclusion Dᗮ (projection Dᗮ v)) zeroResidual
  exact (congrArg (restriction Dᗮ) same).trans (flat (projection Dᗮ v))

theorem stationary_of_constant_factor {p : (Space d)} {r : ℝ} (hr : 0< r) {C : (Space d) → ConnectionTensor d} (hC : ContDiffOn ℝ ∞ C (ball p r))
    (sym : ∀ y ∈ ball p r, CubicSymmetric (C y))
    (hD : ∀ y ∈ ball p r, ∀ z ∈ D, fderiv ℝ C y z = 0 ∧ ∀ l w, (fderiv ℝ C y l) z w = 0) {c : ConnectionTensor (Module.finrank ℝ Dᗮ)} (hc : ∀ a ∈ ball 0 r, field D C p a=c) :
    fderiv ℝ C p=0 := by
  have near : ball p r ∈ 𝓝 p := isOpen_ball.mem_nhds (mem_ball_self hr)
  have flat : field D C p =ᶠ[𝓝 0] (fun _ ↦ c) :=
    (show ∀ᶠ a in 𝓝 (0 : Space (Module.finrank ℝ Dᗮ)), a ∈ ball 0 r
      from ball_mem_nhds _ hr).mono hc
  exact stationary_linear_factor D (fderiv ℝ C p)
    (derivative_symmetric near hC sym)
    (fun z hz ↦ (hD p (mem_ball_self hr) z hz).1)
    (fun z hz ↦ (hD p (mem_ball_self hr) z hz).2)
    (restricted_derivative_of_constant
      (U := Space (Module.finrank ℝ Dᗮ)) (E := Space d) (F := ConnectionTensor d)
      (G := ConnectionTensor (Module.finrank ℝ Dᗮ))
      (inclusion Dᗮ) (restriction Dᗮ) C p c
      ((hC.contDiffAt near).differentiableAt (by simp)) flat)

private theorem smaller_complement {D : Submodule ℝ (Space d)} {z : (Space d)} (hz : z ∈ D) (hn : z≠0) : Module.finrank ℝ Dᗮ< d := by
  let : Nontrivial D := ⟨⟨⟨z,hz⟩,0,fun h ↦ hn (congrArg Subtype.val h)⟩⟩
  have hpos : 0< Module.finrank ℝ D := Module.finrank_pos_iff.mpr inferInstance
  have hsum := D.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  omega

private theorem lift_registered_geodesic {d m : ℕ}
    {B : Space d → ConnectionTensor d} {L : Space m → ConnectionTensor m}
    {U : Set (Space m)} {Ω : Set (Space d)} (p : Space d)
    (I : Space m →L[ℝ] Space d) (maps : MapsTo (fun w ↦ p + I w) U Ω)
    (force : ∀ w ∈ U, ∀ v, I (L w v v) = B (p + I w) (I v) (I v))
    (γ : ℝ → Space m) (geo : Geodesic U L γ) :
    Geodesic Ω B (fun t ↦ p + I (γ t)) ∧ ∀ t ∈ Icc (0:ℝ) 1,
      deriv (fun u ↦ p + I (γ u)) t = I (deriv γ t) := by
  have velocity (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      deriv (fun u ↦ p + I (γ u)) t = I (deriv γ t) :=
    ((I.hasFDerivAt.comp_hasDerivAt t ((geo.2.1 t ht).differentiableAt (by norm_num)).hasDerivAt).const_add p).deriv
  refine ⟨⟨maps.comp geo.1, fun t ht ↦ contDiffAt_const.add (I.contDiff.contDiffAt.comp t (geo.2.1 t ht)), ?_⟩, velocity⟩
  intro t ht
  have hc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have smooth : ContDiffAt ℝ 1 (deriv γ) t := by
    change ContDiffAt ℝ 1 (fun x ↦ (fderiv ℝ γ x) (1:ℝ)) t
    exact ((geo.2.1 t hc).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have ev : deriv (fun u ↦ p + I (γ u)) =ᶠ[𝓝 t] fun u ↦ I (deriv γ u) :=
    (show ∀ᶠ u in 𝓝 t, u ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds ht.1 ht.2).mono
      fun u hu ↦ velocity u ⟨hu.1.le,hu.2.le⟩
  have accel : deriv (fun u ↦ I (deriv γ u)) t = I (deriv (deriv γ) t) :=
    (I.hasFDerivAt.comp_hasDerivAt t (smooth.differentiableAt (by norm_num)).hasDerivAt).deriv
  rw [ev.deriv_eq, accel, velocity t hc, ← force (γ t) (geo.1 hc), ← I.map_add, geo.2.2 t ht, map_zero]

private theorem factor_midpoint {d : ℕ} {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    (hm : MidpointInvariant Ω B) (D : Submodule ℝ (Space d)) (p : Space d) (s : ℝ)
    {L : Space (Module.finrank ℝ Dᗮ) → ConnectionTensor (Module.finrank ℝ Dᗮ)}
    (maps : MapsTo (liftPoint D p) (ball 0 s) Ω)
    (force : ∀ a ∈ ball 0 s, ∀ v, inclusion Dᗮ (L a v v) =
      B (liftPoint D p a) (inclusion Dᗮ v) (inclusion Dᗮ v)) :
    MidpointInvariant (ball 0 s) L := by
  intro a ha
  obtain ⟨δ, r, hδ, hr, midpoint⟩ := hm (liftPoint D p a) (maps ha)
  refine ⟨δ, r, hδ, hr, ?_⟩
  intro γ η hγ hη near start finish slowγ slowη
  let I := inclusion Dᗮ
  let J := liftPoint D p
  obtain ⟨g, dg⟩ := lift_registered_geodesic (B := B) p I maps force γ hγ
  obtain ⟨h, dh⟩ := lift_registered_geodesic (B := -B) p I maps (fun w hw v ↦ by
    change I (-(L w v v)) = -(B (J w) (I v) (I v))
    rw [map_neg, force w hw]) η hη
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have valid := midpoint (fun t ↦ J (γ t)) (fun t ↦ J (η t)) g h
    (mem_ball.mpr ((lift_dist D p (γ 0) a).trans_lt (mem_ball.mp near)))
    (congrArg J start) (congrArg J finish)
    (by change ‖deriv (fun u ↦ p + I (γ u)) 0‖ < r
        rw [dg 0 h0]; exact (inclusion_norm Dᗮ _).trans_lt slowγ)
    (by change ‖deriv (fun u ↦ p + I (η u)) 0‖ < r
        rw [dh 0 h0]; exact (inclusion_norm Dᗮ _).trans_lt slowη)
  change p + I (γ (1/2)) + (p + I (η (1/2))) = p + I (γ 0) + (p + I (γ 1)) at valid
  have pair : I (γ (1/2) + η (1/2)) = I (γ 0 + γ 1) := by
    rw [map_add,map_add]
    apply add_left_cancel (a := p + p)
    simpa only [add_assoc, add_left_comm, add_comm] using valid
  have projected := congrArg (projection Dᗮ) pair
  simpa only [I, projection_inclusion] using projected


theorem dimension_reduction_factor : OMA.R_arxiv_2609_07551_R1.H3 := by
  intro d Ω B hΩ smooth sym midpoint p hp s hs sub D nonzero block
  obtain ⟨w, hw, hn⟩ : ∃ w ∈ D, w ≠ 0 := by
    by_contra! every
    apply nonzero
    ext z
    simp only [Submodule.mem_bot]
    exact ⟨fun hz ↦ every z hz, fun h ↦ h.symm ▸ D.zero_mem⟩
  let m := Module.finrank ℝ Dᗮ
  let L : Space m → ConnectionTensor m := field D B p
  have maps : MapsTo (liftPoint D p) (ball 0 s) Ω := fun _ hy ↦ sub (lift_mem D hy)
  have force (a : Space m) (ha : a ∈ ball 0 s) (v : Space m) :
      inclusion Dᗮ (L a v v) = B (liftPoint D p a) (inclusion Dᗮ v) (inclusion Dᗮ v) := by
    change inclusion Dᗮ ((restriction Dᗮ (B (liftPoint D p a))) v v) = _
    rw [restriction_product, inclusion_projection]
    apply Dᗮ.starProjection_eq_self_iff.mpr
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, cyclic (sym _ (maps ha))]
    have hv : inclusion Dᗮ v ∈ Dᗮ := ((coordinates Dᗮ).symm v).property
    rw [Submodule.mem_orthogonal] at hv
    exact hv _ ((block _ (lift_mem D ha) u hu).2.2 _)
  refine ⟨m, smaller_complement hw hn, rfl, L, smooth_field D (smooth.mono sub), ?_,
    factor_midpoint midpoint D p s maps force, ?_⟩
  · intro a ha u v w
    have h := sym _ (maps ha) (inclusion Dᗮ u) (inclusion Dᗮ v) (inclusion Dᗮ w)
    let c := B (liftPoint D p a)
    have readout (i j k : Space m) :
        ⟪(restriction Dᗮ c) i j, k⟫_ℝ =
          ⟪c (inclusion Dᗮ i) (inclusion Dᗮ j), inclusion Dᗮ k⟫_ℝ := by
      rw [restriction_product, projection_inner]
    exact ⟨(readout u v w).trans (h.1.trans (readout v u w).symm),
      (readout u v w).trans (h.2.trans (readout u w v).symm)⟩
  · intro constant
    exact stationary_of_constant_factor D hs (smooth.mono sub)
      (fun y hy ↦ sym y (sub hy))
      (fun y hy z hz ↦ ⟨(block y hy z hz).1, (block y hy z hz).2.1⟩)
      (fun a ha ↦ constant a ha 0 (mem_ball_self hs))

end MidpointCatalogBridge.RawFactor
end

theorem OMA.solution : OMA.R_arxiv_2609_07551_R1.H3 :=
  MidpointCatalogBridge.RawFactor.dimension_reduction_factor
