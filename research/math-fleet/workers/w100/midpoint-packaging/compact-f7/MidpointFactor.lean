import OMAStatements.S_arxiv_2609_07551
import Mathlib
import MidpointReduction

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


section

open Set Metric
open scoped ContDiff
open OMA.S_arxiv_2609_07551

namespace MidpointCatalogBridge

theorem symmetric_tensor {d : ℕ} {B : ConnectionTensor d} (h : CubicSymmetric B) :
    (∀ u v, B u v = B v u) ∧
      ∀ u v w, inner ℝ (B u v) w = inner ℝ v (B u w) := by
  refine ⟨fun u v => ext_inner_right ℝ (fun w => (h u v w).1), ?_⟩
  intro u v w
  exact (h u v w).2.trans (real_inner_comm v (B u w))

theorem smooth_lift {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (S : Submodule ℝ W) {Ω : Set V} {B : V → W}
    (hB : ContDiffOn ℝ ∞ B Ω) (hS : ∀ x ∈ Ω, B x ∈ S) :
    ∃ C : V → S, ContDiffOn ℝ ∞ C Ω ∧ ∀ x ∈ Ω, (C x : W) = B x := by
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let L := (S.projectionOnto T hT).toContinuousLinearMap
  refine ⟨L ∘ B, L.contDiff.comp_contDiffOn hB, ?_⟩
  intro x hx
  change ((S.projectionOnto T hT (B x) : S) : W) = B x
  rw [Submodule.projectionOnto_apply_of_mem_left hT (hS x hx)]

end MidpointCatalogBridge
end

section

noncomputable section

open Set Metric
open scoped ContDiff InnerProductSpace

namespace EuclideanMidpointRigidity

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cubicSubspace (d : ℕ) :
    Submodule ℝ (Space d →L[ℝ] Space d →L[ℝ] Space d) where
  carrier := {B | (∀ u v, B u v = B v u) ∧
    ∀ u v w, ⟪B u v, w⟫_ℝ = ⟪v, B u w⟫_ℝ}
  zero_mem' := by simp
  add_mem' := by
    rintro B D ⟨hB, hB'⟩ ⟨hD, hD'⟩
    exact ⟨fun u v ↦ by simp [hB u v, hD u v],
      fun u v w ↦ by simp [inner_add_left, inner_add_right, hB', hD']⟩
  smul_mem' := by
    rintro a B ⟨hB, hB'⟩
    exact ⟨fun u v ↦ by simp [hB u v],
      fun u v w ↦ by simp [real_inner_smul_left, real_inner_smul_right, hB']⟩

abbrev Cubic (d : ℕ) : Type := cubicSubspace d

section

instance cubicNormedAddCommGroup (d : ℕ) : NormedAddCommGroup (Cubic d) :=
  Submodule.normedAddCommGroup (𝕜 := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicNormedSpace (d : ℕ) : NormedSpace ℝ (Cubic d) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Space d →L[ℝ] Space d →L[ℝ] Space d)
    (cubicSubspace d)

instance cubicMulAction (d : ℕ) : MulAction ℝ (Cubic d) :=
  (cubicNormedSpace d).toModule.toDistribMulAction.toMulAction

end

variable {d : ℕ}

def K (c : (Cubic d)) (u v : (Space d)) : (Space d) := c.val u v

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

theorem K_selfAdjoint (c : (Cubic d)) (u v w : (Space d)) :
    ⟪K c u v, w⟫_ℝ = ⟪v, K c u w⟫_ℝ := c.property.2 u v w

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

@[simp] theorem K_sub_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c - a) u v = K c u v - K a u v := rfl

@[simp] theorem K_neg_coeff (c : (Cubic d)) (u v : (Space d)) : K (-c) u v = -K c u v := rfl

@[simp] theorem K_smul_coeff (r : ℝ) (c : (Cubic d)) (u v : (Space d)) :
    K (r • c) u v = r • K c u v := rfl

@[simp] theorem K_add_left (c : (Cubic d)) (u v w : (Space d)) :
    K c (u + v) w = K c u w + K c v w := by simp [K]

@[simp] theorem K_add_right (c : (Cubic d)) (u v w : (Space d)) :
    K c u (v + w) = K c u v + K c u w := by simp [K]

@[simp] theorem K_smul_left (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c (r • u) v = r • K c u v := by simp [K]

@[simp] theorem K_smul_right (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c u (r • v) = r • K c u v := by simp [K]

@[simp] theorem K_neg_left (c : (Cubic d)) (u v : (Space d)) : K c (-u) v = -K c u v := by simp [K]

@[simp] theorem K_neg_right (c : (Cubic d)) (u v : (Space d)) : K c u (-v) = -K c u v := by simp [K]

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.OrthogonalFactor
variable {d : ℕ} (V : Submodule ℝ (Space d))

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

def restrictBilinear (c : Cubic d) : (Space (Module.finrank ℝ V)) →L[ℝ] (Space (Module.finrank ℝ V)) →L[ℝ] (Space (Module.finrank ℝ V)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ (projection V).comp ((c.val (inclusion V a)).comp (inclusion V))
      map_add' := by intro a b; ext v : 1; simp only [map_add,add_apply,ContinuousLinearMap.comp_apply]
      map_smul' := by intro r a; ext v : 1; simp only [map_smul,smul_apply,ContinuousLinearMap.comp_apply,RingHom.id_apply] }

def restriction : Cubic d →L[ℝ] Cubic (Module.finrank ℝ V) := by
  haveI : FiniteDimensional ℝ (Cubic d) := FiniteDimensional.finiteDimensional_submodule (K := ℝ) (V := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (cubicSubspace d)
  let L : Cubic d →ₗ[ℝ] Cubic (Module.finrank ℝ V) :=
    { toFun := fun c ↦ ⟨restrictBilinear V c,fun a b ↦ congrArg (projection V) (K_symm c _ _),fun a b e ↦ by
          change ⟪projection V (K c (inclusion V a) (inclusion V b)),e⟫_ℝ =
            ⟪b,projection V (K c (inclusion V a) (inclusion V e))⟫_ℝ
          rw [projection_inner,real_inner_comm _ b,projection_inner,K_selfAdjoint]; exact real_inner_comm _ _⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        exact ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ map_add (projection V) _ _
      map_smul' := by
        intro r a
        apply Subtype.ext
        exact ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ map_smul (projection V) r _ }
  exact L.toContinuousLinearMap

theorem restriction_product (c : Cubic d) (a b : (Space (Module.finrank ℝ V))) :
    K (restriction V c) a b=projection V (K c (inclusion V a) (inclusion V b)) := rfl

end EuclideanMidpointRigidity.OrthogonalFactor

end
end

section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis

theorem inner_slot {d : ℕ} (c : Cubic d) (x y z : Space d) :
    ⟪K c x y,z⟫_ℝ = ⟪K c z x,y⟫_ℝ := by
  rw [K_selfAdjoint, real_inner_comm y, K_symm c x z]

end EuclideanMidpointRigidity.FixedAxis
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def fixedDirections (C : (Space d) → (Cubic d)) (W : Set (Space d)) : Submodule ℝ (Space d) where
  carrier := {z | ∀ p ∈ W, fderiv ℝ C p z=0 ∧ ∀ l v, K (fderiv ℝ C p l) z v=0}
  zero_mem' := by simp [K]
  add_mem' := by
    intro a b ha hb p hp
    obtain ⟨h₁,h₂⟩ := ha p hp
    obtain ⟨h₃,h₄⟩ := hb p hp
    exact ⟨(LinearMap.ker (fderiv ℝ C p).toLinearMap).add_mem h₁ h₃, fun l v ↦ by rw [K_add_left,h₂,h₄,add_zero]⟩
  smul_mem' := by
    intro a b hb p hp
    obtain ⟨h₁,h₂⟩ := hb p hp
    exact ⟨(LinearMap.ker (fderiv ℝ C p).toLinearMap).smul_mem a h₁, fun l v ↦ by rw [K_smul_left,h₂,smul_zero]⟩

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.OrthogonalFactor
variable {d : ℕ} (D : Submodule ℝ (Space d))

theorem residual_mem (v : (Space d)) : v-inclusion Dᗮ (projection Dᗮ v) ∈ D := by
  rw [inclusion_projection]
  have h := Dᗮ.sub_starProjection_mem_orthogonal v
  rwa [D.orthogonal_orthogonal] at h

theorem project_product {c : Cubic d} (hc : ∀ a ∈ D, ∀ b, K c a b ∈ D) (v w : (Space d)) :
    projection Dᗮ (K c v w)=K (restriction Dᗮ c) (projection Dᗮ v) (projection Dᗮ w) := by
  let I := inclusion Dᗮ
  let P := projection Dᗮ
  have left (a b : (Space d)) : P (K c a b)=P (K c (I (P a)) b) := by
    let m := a-I (P a)
    have hz : P (K c m b)=0 := projection_zero_of_orthogonal Dᗮ (D.orthogonal_orthogonal.symm ▸ hc m (residual_mem D a) b)
    calc
      _ = P (K c (m+I (P a)) b) := by dsimp [m]; rw [sub_add_cancel]
      _ = _ := by rw [K_add_left,map_add,hz,zero_add]
  rw [restriction_product]
  exact (left v w).trans ((congrArg P (K_symm c (I (P v)) w)).trans ((left w (I (P v))).trans (congrArg P (K_symm c _ _))))

theorem zero_of_restriction {j : Cubic d} (hj : ∀ a ∈ D, ∀ b, K j a b=0) (hr : restriction Dᗮ j=0) : j=0 := by
  have hi (v w : (Space d)) : K j v w ∈ Dᗮ := by
    rw [Submodule.mem_orthogonal]
    intro a ha
    rw [real_inner_comm,FixedAxis.inner_slot,hj a ha,inner_zero_left]
  apply Subtype.ext
  ext v w : 2
  change K j v w=0
  have h := project_product D (fun a ha b ↦ (hj a ha b).symm ▸ D.zero_mem) v w
  rw [hr] at h
  change projection Dᗮ (K j v w)=0 at h
  have he := congrArg (inclusion Dᗮ) h
  rw [inclusion_projection,map_zero] at he
  exact ((Dᗮ.starProjection_eq_self_iff.mpr (hi v w)).symm).trans he

def liftPoint (p : (Space d)) (a : (Space (Module.finrank ℝ Dᗮ))) := p+inclusion Dᗮ a

def field (C : (Space d) → Cubic d) (p : (Space d)) (a : (Space (Module.finrank ℝ Dᗮ))) := restriction Dᗮ (C (liftPoint D p a))

theorem lift_dist (p : (Space d)) (a b : (Space (Module.finrank ℝ Dᗮ))) : dist (liftPoint D p a) (liftPoint D p b)=dist a b := by
  simp only [liftPoint,dist_eq_norm,add_sub_add_left_eq_sub,← map_sub,inclusion_norm]

theorem lift_mem {p : (Space d)} {a : (Space (Module.finrank ℝ Dᗮ))} {r : ℝ} (ha : a ∈ ball 0 r) : liftPoint D p a ∈ ball p r := by
  simpa only [liftPoint,mem_ball,dist_eq_norm,add_sub_cancel_left,inclusion_norm,sub_zero] using ha

theorem smooth_field {p : (Space d)} {r : ℝ} {C : (Space d) → Cubic d} (hC : ContDiffOn ℝ ∞ C (ball p r)) :
    ContDiffOn ℝ ∞ (field D C p) (ball 0 r) :=
  (restriction Dᗮ).contDiff.comp_contDiffOn (hC.comp ((contDiff_const.add (inclusion Dᗮ).contDiff).contDiffOn) (fun _ h ↦ lift_mem D h))

set_option maxHeartbeats 1200000 in
theorem stationary_of_constant_factor {p : (Space d)} {r : ℝ} (hr : 0< r) {C : (Space d) → Cubic d} (hC : ContDiffOn ℝ ∞ C (ball p r))
    (hD : D ≤ fixedDirections C (ball p r)) {c : Cubic (Module.finrank ℝ Dᗮ)} (hc : ∀ a ∈ ball 0 r, field D C p a=c) :
    fderiv ℝ C p=0 := by
  let I := inclusion Dᗮ
  let P := projection Dᗮ
  let J := fderiv ℝ C p
  have hp : p ∈ ball p r := mem_ball_self hr
  have h₀ : liftPoint D p (0:(Space (Module.finrank ℝ Dᗮ)))=p := by simp [liftPoint]
  have hd := ((hC.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have dl : HasFDerivAt (liftPoint D p) I 0 := I.hasFDerivAt.const_add p
  have h₁ : HasFDerivAt ((restriction Dᗮ) ∘ C) ((restriction Dᗮ).comp J) (liftPoint D p 0) := by
    rw [h₀]; exact (restriction Dᗮ).hasFDerivAt.comp p hd
  have hF := h₁.comp 0 dl
  have he : field D C p =ᶠ[𝓝 0] (fun _ ↦ c) :=
    (show ∀ᶠ a in 𝓝 (0:(Space (Module.finrank ℝ Dᗮ))), a ∈ ball 0 r from ball_mem_nhds _ hr).mono hc
  change HasFDerivAt (field D C p) (((restriction Dᗮ).comp J).comp I) (0:(Space (Module.finrank ℝ Dᗮ))) at hF
  have hJ := hF.unique ((hasFDerivAt_const c (0:(Space (Module.finrank ℝ Dᗮ)))).congr_of_eventuallyEq he)
  ext v : 1
  apply zero_of_restriction D (fun a ha b ↦ (hD ha p hp).2 v b)
  have h := DFunLike.congr_fun hJ (P v)
  change restriction Dᗮ (J (I (P v)))=0 at h
  have hh : J (v-I (P v))=0 := (hD (residual_mem D v) p hp).1
  have pull : J v=J (I (P v)) := sub_eq_zero.mp ((J.map_sub v (I (P v))).symm.trans hh)
  change restriction Dᗮ (J v)=0
  rwa [pull]

end EuclideanMidpointRigidity.OrthogonalFactor

end
end

section

noncomputable section
open Set Metric
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
open OrthogonalFactor
variable {d : ℕ}

private theorem smaller_complement {D : Submodule ℝ (Space d)} {z : (Space d)} (hz : z ∈ D) (hn : z≠0) : Module.finrank ℝ Dᗮ< d := by
  let : Nontrivial D := ⟨⟨⟨z,hz⟩,0,fun h ↦ hn (congrArg Subtype.val h)⟩⟩
  have hpos : 0< Module.finrank ℝ D := Module.finrank_pos_iff.mpr inferInstance
  have hsum := D.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  omega

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant Geodesic)
open EuclideanMidpointRigidity (Cubic)
open EuclideanMidpointRigidity.OrthogonalFactor
namespace MidpointCatalogBridge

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

private theorem linear_readout_calculus {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (read : F → G) (hadd : ∀ x y, read (x+y) = read x + read y)
    (hsmul : ∀ (a : ℝ) x, read (a • x) = a • read x)
    (bound : ∀ x, ‖read x‖ ≤ ‖x‖) {Ω : Set V} {C : V → F} (smooth : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (fun q ↦ read (C q)) Ω ∧
    ∀ y, Ω ∈ 𝓝 y → ∀ v : V, read (fderiv ℝ C y v) = fderiv ℝ (fun q ↦ read (C q)) y v := by
  let A : F →ₗ[ℝ] G := { toFun := read, map_add' := hadd, map_smul' := hsmul }
  let L := A.mkContinuous 1 (fun x ↦ by
    change ‖read x‖ ≤ (1 : ℝ) * ‖x‖
    simpa only [one_mul] using bound x)
  refine ⟨L.contDiff.comp_contDiffOn smooth, ?_⟩
  intro y near v
  have hy := ((smooth.contDiffAt near).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (L.hasFDerivAt.comp y hy).fderiv.symm v

private theorem cubic_readout {n d : ℕ} {Ω : Set (Space n)} {C : Space n → Cubic d}
    (smooth : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) Ω ∧
    ∀ y, Ω ∈ 𝓝 y → ∀ v : Space n,
      ((fderiv ℝ C y v : Cubic d) : ConnectionTensor d) =
        fderiv ℝ (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) y v :=
  @linear_readout_calculus (Space n) (Cubic d) (ConnectionTensor d) _ _
    (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
    (EuclideanMidpointRigidity.cubicNormedSpace d) _ _
    (fun c ↦ c.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) Ω C smooth

theorem dimension_reduction_factor : OMA.R_arxiv_2609_07551_R1.H3 := by
  intro d Ω B openΩ smoothB symmetric midpoint p hp s hs sub D nonzero block
  obtain ⟨C, smoothC, agree⟩ := smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
    smoothB (fun x hx ↦ symmetric_tensor (symmetric x hx))
  have coeff (y : Space d) (hy : y ∈ Ω) (v : Space d) :
      ((fderiv ℝ C y v : Cubic d) : ConnectionTensor d) = fderiv ℝ B y v := by
    have h := (cubic_readout smoothC).2 y (openΩ.mem_nhds hy) v
    have eq : (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) =ᶠ[𝓝 y] B :=
      (show ∀ᶠ q in 𝓝 y, q ∈ Ω from openΩ.mem_nhds hy).mono fun q hq ↦ agree q hq
    exact h.trans (DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) v)
  have fixed : D ≤ EuclideanMidpointRigidity.fixedDirections C (ball p s) := by
    intro z hz y hy
    have data := block y hy z hz
    refine ⟨Subtype.ext ((coeff y (sub hy) z).trans data.1), ?_⟩
    intro v w
    change ((fderiv ℝ C y v : Cubic d) : ConnectionTensor d) z w = 0
    rw [coeff y (sub hy) v]
    exact data.2.1 v w
  obtain ⟨z,hz,hn⟩ : ∃ z ∈ D, z ≠ 0 := by
    by_contra! allzero
    apply nonzero
    ext z
    simp only [Submodule.mem_bot]
    exact ⟨fun hz ↦ allzero z hz, fun h ↦ h.symm ▸ D.zero_mem⟩
  let m := Module.finrank ℝ Dᗮ
  let L : Space m → ConnectionTensor m := fun a ↦ (field D C p a).val
  have maps : MapsTo (liftPoint D p) (ball 0 s) Ω := fun _ hy ↦ sub (lift_mem D hy)
  have force (a : Space m) (ha : a ∈ ball 0 s) (v : Space m) :
      inclusion Dᗮ (L a v v) = B (liftPoint D p a) (inclusion Dᗮ v) (inclusion Dᗮ v) := by
    let c := C (liftPoint D p a)
    rw [← agree _ (maps ha)]
    change inclusion Dᗮ (EuclideanMidpointRigidity.K (restriction Dᗮ c) v v) =
      EuclideanMidpointRigidity.K c (inclusion Dᗮ v) (inclusion Dᗮ v)
    rw [restriction_product, inclusion_projection]
    apply Dᗮ.starProjection_eq_self_iff.mpr
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, EuclideanMidpointRigidity.FixedAxis.inner_slot]
    have hv : inclusion Dᗮ v ∈ Dᗮ := ((coordinates Dᗮ).symm v).property
    rw [Submodule.mem_orthogonal] at hv
    apply hv
    change ((C (liftPoint D p a) : Cubic d) : ConnectionTensor d) u (inclusion Dᗮ v) ∈ D
    rw [agree _ (maps ha)]
    exact (block _ (lift_mem D ha) u hu).2.2 _
  refine ⟨m, EuclideanMidpointRigidity.smaller_complement hz hn, rfl, L,
    (cubic_readout (smooth_field D (smoothC.mono sub))).1, ?_,
    factor_midpoint midpoint D p s maps force, ?_⟩
  · intro a _ u v w
    let c := field D C p a
    change ⟪EuclideanMidpointRigidity.K c u v, w⟫_ℝ = ⟪EuclideanMidpointRigidity.K c v u, w⟫_ℝ ∧
      ⟪EuclideanMidpointRigidity.K c u v, w⟫_ℝ = ⟪EuclideanMidpointRigidity.K c u w, v⟫_ℝ
    exact ⟨congrArg (fun x : Space m ↦ ⟪x,w⟫_ℝ) (EuclideanMidpointRigidity.K_symm c u v),
      (EuclideanMidpointRigidity.K_selfAdjoint c u v w).trans (real_inner_comm _ _)⟩
  · intro constant
    have hc : ∀ a ∈ ball 0 s, field D C p a = field D C p 0 :=
      fun a ha ↦ Subtype.ext (constant a ha 0 (mem_ball_self hs))
    have stat := stationary_of_constant_factor D hs (smoothC.mono sub) fixed hc
    apply ContinuousLinearMap.ext
    intro v
    simpa [stat] using (coeff p hp v).symm

end MidpointCatalogBridge
end
end
