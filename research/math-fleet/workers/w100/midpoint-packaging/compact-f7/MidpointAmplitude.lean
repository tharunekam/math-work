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

noncomputable abbrev midpointTime : ℝ := 1 / 2

def obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) :=
  2 • K c h (K (J h) h h) + 5 • K (J (K c h h)) h h - 4 • K (J h) h (K c h h)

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
open Set Metric
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem unitize {v : (Space d)} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hn := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem norm_le_of_unit_tests {v : (Space d)} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ w : (Space d), ‖w‖ = 1 → ⟪v,w⟫_ℝ ≤ b) : ‖v‖ ≤ b := by
  by_cases hz : v = 0
  · simpa [hz] using hb
  have h := hs _ (unitize hz)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have hnorm : ‖v‖⁻¹ * ‖v‖^2 = ‖v‖ := by field_simp
  rwa [hnorm] at h

private theorem attaining_vector {x w : (Space d)} {m : ℝ} (hm : 0 ≤ m)
    (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ m) (hpair : ⟪x,w⟫_ℝ = m) : x = m • w := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := norm_sub_sq_real x (m • w)
  rw [real_inner_smul_right, hpair, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm, hw, mul_one] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, norm_nonneg (x-m • w)]

private theorem unit_pair_to_quadratic {c : (Cubic d)} {m : ℝ}
    (h : ∀ v w : (Space d), ‖v‖ = 1 → ‖w‖ = 1 → ⟪K c v v,w⟫_ℝ ≤ m)
    {w : (Space d)} (hw : ‖w‖ = 1) (v : (Space d)) : ⟪K c v v,w⟫_ℝ ≤ m*‖v‖^2 := by
  by_cases hz : v = 0
  · simp [hz, K]
  have hu := h _ w (unitize hz) hw
  simp only [K_smul_left, K_smul_right, real_inner_smul_left] at hu
  have hn := norm_pos_iff.mpr hz
  field_simp [hn.ne'] at hu
  linarith only [hu]

private theorem unit_pair_to_triple {c : (Cubic d)} {m : ℝ}
    (h : ∀ v w : (Space d), ‖v‖ = 1 → ‖w‖ = 1 → ⟪K c v v,w⟫_ℝ ≤ m)
    {u v w : (Space d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ⟪K c u v,w⟫_ℝ ≤ m := by
  have h₁ := unit_pair_to_quadratic h hw (u+v)
  have h₂ := unit_pair_to_quadratic h (show ‖-w‖=1 by simpa using hw) (u-v)
  rw [norm_add_sq_real, hu, hv] at h₁
  rw [norm_sub_sq_real, hu, hv] at h₂
  simp only [sub_eq_add_neg, K_add_left, K_add_right, K_neg_left, K_neg_right,
    K_symm c v u, inner_add_left, inner_neg_right, inner_neg_left] at h₁ h₂
  linarith only [h₁,h₂]

theorem cubic_diagonal_norm_bound (c : (Cubic d)) (a : ℝ) (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖ = 1 → ⟪K c u u,u⟫_ℝ ≤ a) (z : (Space d)) :
    ‖K c z z‖ ≤ a*‖z‖^2 := by
  by_cases hz : z = 0
  · simp [hz,K]
  let S : Set (Space d) := sphere (0:(Space d)) 1
  let f := fun p : (Space d) × (Space d) ↦ ⟪K c p.1 p.1,p.2⟫_ℝ
  let g := fun p : (Space d) × (Space d) ↦ ⟪p.1,p.2⟫_ℝ
  have hf : Continuous f := by
    exact (((c.val.continuous.comp continuous_fst).clm_apply continuous_fst).inner continuous_snd)
  have hg : Continuous g := continuous_fst.inner continuous_snd
  have memS (v : (Space d)) : v ∈ S ↔ ‖v‖ = 1 := by simp [S]
  have hS : IsCompact S := isCompact_sphere _ _
  have hne : S.Nonempty := ⟨_, (memS _).mpr (unitize hz)⟩
  obtain ⟨p,hp,hm⟩ := (hS.prod hS).exists_isMaxOn (hne.prod hne) hf.continuousOn
  let m := f p
  let T := (S ×ˢ S) ∩ {q | f q = m}
  have hT : IsCompact T := (hS.prod hS).inter_right (isClosed_eq hf continuous_const)
  obtain ⟨⟨v,w⟩,hwit,halign⟩ := hT.exists_isMaxOn ⟨p,hp,rfl⟩ hg.continuousOn
  have hv := (memS _).mp hwit.1.1
  have hw := (memS _).mp hwit.1.2
  have hpair : ⟪K c v v,w⟫_ℝ = m := hwit.2
  have hub (i j : (Space d)) (hi : ‖i‖=1) (hj : ‖j‖=1) : ⟪K c i i,j⟫_ℝ ≤ m :=
    hm (show (i,j) ∈ S ×ˢ S from ⟨(memS _).mpr hi, (memS _).mpr hj⟩)
  have hm₀ : 0 ≤ m := by
    have hn := hub v (-w) hv (by simpa using hw)
    rw [inner_neg_right, hpair] at hn
    linarith
  have hvv : K c v v = m • w := attaining_vector hm₀ hw
    (norm_le_of_unit_tests hm₀ (fun j hj ↦ hub v j hv hj)) hpair
  have hvw : K c v w = m • v := by
    apply attaining_vector hm₀ hv (norm_le_of_unit_tests hm₀ (fun j hj ↦ unit_pair_to_triple hub hv hw hj))
    rw [K_selfAdjoint, real_inner_comm (K c v v) w, hpair]
  have han : 0 ≤ ⟪v,w⟫_ℝ := by
    have hn : (-v,w) ∈ T := ⟨⟨(memS _).mpr (by simpa using hv),hwit.1.2⟩, by simpa [f] using hpair⟩
    have h := halign hn
    change ⟪-v,w⟫_ℝ ≤ ⟪v,w⟫_ℝ at h
    rw [inner_neg_left] at h
    linarith
  let R := ‖v+w‖
  have hR : R^2 = 2 + 2*⟪v,w⟫_ℝ := by rw [norm_add_sq_real, hv, hw]; ring
  have hR₀ : 0 < R := by nlinarith [show 0 ≤ R from norm_nonneg _]
  let u := R⁻¹ • (v+w)
  have hunit : ‖u‖ = 1 := unitize (norm_pos_iff.mp hR₀)
  have hprod : K c v u = m • u := by
    simp only [u, K_smul_right, K_add_right, hvv, hvw]
    module
  have hnew : (u,v) ∈ T := by
    refine ⟨⟨(memS u).mpr hunit,(memS v).mpr hv⟩, ?_⟩
    change ⟪K c u u,v⟫_ℝ = m
    rw [K_selfAdjoint, K_symm c u v, hprod, real_inner_smul_right, real_inner_self_eq_norm_sq, hunit]
    ring
  have hmono := halign hnew
  change ⟪R⁻¹ • (v+w),v⟫_ℝ ≤ ⟪v,w⟫_ℝ at hmono
  rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hv,
    real_inner_comm v w, ← div_eq_inv_mul] at hmono
  have hlt := (div_le_iff₀ hR₀).mp hmono
  have hRle : R ≤ 2*⟪v,w⟫_ℝ := by
    apply le_of_mul_le_mul_right (a := R) _ hR₀
    nlinarith only [hR,hlt]
  have hupper := real_inner_le_norm v w
  rw [hv,hw,one_mul] at hupper
  have heq : ⟪v,w⟫_ℝ = 1 := by
    have hp := pow_le_pow_left₀ hR₀.le hRle 2
    by_contra hne'
    have hlt' := lt_of_le_of_ne hupper hne'
    nlinarith [mul_neg_of_pos_of_neg (show 0 < 2*⟪v,w⟫_ℝ +1 by linarith) (sub_neg.mpr hlt')]
  have hvw' : v = w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [norm_sub_sq_real v w, show 0 ≤ ‖v-w‖ from norm_nonneg _]
  have hma : m ≤ a := by simpa [← hvw', ← hpair] using diag v hv
  apply norm_le_of_unit_tests (mul_nonneg ha (sq_nonneg _))
  intro i hi
  exact (unit_pair_to_quadratic hub hi z).trans (mul_le_mul_of_nonneg_right hma (sq_nonneg _))

theorem maximizing_axis_product {c : (Cubic d)} {a : ℝ} (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖ = 1 → ⟪K c u u,u⟫_ℝ ≤ a)
    {e : (Space d)} (he : ‖e‖=1) (hmax : ⟪K c e e,e⟫_ℝ = a) : K c e e = a • e := by
  apply attaining_vector ha he _ hmax
  simpa [he] using cubic_diagonal_norm_bound c a ha diag e

end EuclideanMidpointRigidity
end
end

section

open Set Filter Metric
open scoped Topology

namespace EuclideanMidpointRigidity

theorem left_le_right_of_stationary_support {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (htouch : ∀ x ∈ Ico a b, ∃ g : ℝ → ℝ, HasDerivAt g 0 x ∧ g x = F x ∧
      ∀ y ∈ Icc a b, g y ≤ F y) : F a ≤ F b := by
  have h := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun x ↦ -F x) (B := fun _ ↦ -F a) (B' := fun _ ↦ (0 : ℝ))
    hF.neg (le_refl _) continuousOn_const
    (fun x _ ↦ (hasDerivAt_const x _).hasDerivWithinAt) ?_
    (x := b) ⟨hab, le_refl b⟩
  · exact neg_le_neg_iff.mp h
  intro x hx r hr
  obtain ⟨g, hg, hgf, hle⟩ := htouch x hx
  have hn : HasDerivWithinAt (fun x ↦ -g x) 0 (Ioi x) x := by
    convert! hg.neg.hasDerivWithinAt (s := Ioi x) using 1
    simp
  apply Filter.Eventually.frequently
  filter_upwards [hn.limsup_slope_le' (lt_irrefl x) hr,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hsl hxy hyb
  apply lt_of_le_of_lt _ hsl
  rw [slope_def_field, slope_def_field]
  exact div_le_div_of_nonneg_right (by rw [hgf]; linarith [hle y ⟨hx.1.trans hxy.le, hyb.le⟩])
    (sub_nonneg.mpr hxy.le)

theorem constant_of_stationary_supports {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ContinuousOn F Ω)
    (htouch : ∀ x ∈ Ω, ∃ g : V → ℝ, HasFDerivAt g (0 : V →L[ℝ] ℝ) x ∧ g x = F x ∧
      ∀ y ∈ Ω, g y ≤ F y) : ∃ a : ℝ, ∀ x ∈ Ω, F x = a := by
  have along {S : Set V} (hS : Convex ℝ S) (hsub : S ⊆ Ω) {p q : V}
      (hp : p ∈ S) (hq : q ∈ S) : F p ≤ F q := by
    let z := fun t : ℝ ↦ p + t • (q-p)
    have hz (t : ℝ) : HasDerivAt z (q-p) t := by
      simpa [z] using ((hasDerivAt_id t).smul_const (q-p)).const_add p
    have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ Ω := by
      apply hsub
      rw [show z t = (1-t) • p + t • q by dsimp [z]; module]
      exact hS hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hcont : ContinuousOn (F ∘ z) (Icc 0 1) :=
      hF.comp (fun t _ ↦ (hz t).continuousAt.continuousWithinAt) (fun _ ht ↦ hmem ht)
    have h := left_le_right_of_stationary_support zero_le_one hcont ?_
    · simpa [z] using h
    intro t ht
    obtain ⟨g, hg, heq, hle⟩ := htouch (z t) (hmem ⟨ht.1, ht.2.le⟩)
    refine ⟨g ∘ z, ?_, heq, fun s hs ↦ hle _ (hmem hs)⟩
    simpa using hg.comp_hasDerivAt t (hz t)
  have hder (x : V) (hx : x ∈ Ω) : HasFDerivAt F (0 : V →L[ℝ] ℝ) x := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    apply (hasFDerivAt_const (F x) x).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact le_antisymm (along (convex_ball x r) hball hy (mem_ball_self hr))
      (along (convex_ball x r) hball (mem_ball_self hr) hy)
  exact hΩ.exists_is_const_of_fderiv_eq_zero hconn
    (fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hder x hx).fderiv)

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def directionProfile (z : (Space d)) : (Cubic d) →L[ℝ] ℝ :=
  (innerSL ℝ z).comp (((ContinuousLinearMap.apply ℝ (Space d) z).comp
    (ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) z)).comp (cubicSubspace d).subtypeL)

theorem directionProfile_apply (z : (Space d)) (c : (Cubic d)) :
    directionProfile z c = ⟪K c z z,z⟫_ℝ := by
  change ⟪z,K c z z⟫_ℝ = _
  exact real_inner_comm _ _

theorem continuous_directionProfile :
    Continuous (fun p : (Cubic d) × (Space d) ↦ directionProfile p.2 p.1) := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have h : Continuous (fun p : (Cubic d) × (Space d) ↦ inc p.1) := inc.continuous.comp continuous_fst
  simp only [directionProfile_apply]
  exact ((h.clm_apply continuous_snd).clm_apply continuous_snd).inner continuous_snd

def amplitude (c : (Cubic d)) : ℝ :=
  sSup ((fun z : (Space d) ↦ directionProfile z c) '' closedBall 0 1)

theorem continuous_amplitude : Continuous (amplitude (d := d)) :=
  (isCompact_closedBall (0:(Space d)) 1).continuous_sSup continuous_directionProfile

theorem exists_maximizing_direction (c : (Cubic d)) :
    ∃ z ∈ closedBall (0:(Space d)) 1, amplitude c=directionProfile z c ∧
      ∀ w ∈ closedBall (0:(Space d)) 1, directionProfile w c ≤ directionProfile z c := by
  apply (isCompact_closedBall (0:(Space d)) 1).exists_sSup_image_eq_and_ge
    ⟨0,mem_closedBall_self zero_le_one⟩
  exact (continuous_directionProfile.comp (Continuous.prodMk_right c)).continuousOn

theorem directionProfile_le_amplitude {z : (Space d)} (hz : z ∈ closedBall (0:(Space d)) 1) (c : (Cubic d)) :
    directionProfile z c ≤ amplitude c := by
  obtain ⟨w,_,hw,hm⟩ := exists_maximizing_direction c
  rw [hw]
  exact hm z hz

theorem amplitude_nonneg (c : (Cubic d)) : 0 ≤ amplitude c := by
  simpa [directionProfile_apply,K] using directionProfile_le_amplitude
    (z := (0:(Space d))) (mem_closedBall_self zero_le_one) c

theorem amplitude_eq_zero_iff (c : (Cubic d)) : amplitude c=0 ↔ c=0 := by
  constructor
  · intro ha
    have hub (z : (Space d)) (hz : ‖z‖=1) : ⟪K c z z,z⟫_ℝ ≤ 0 := by
      rw [← ha,← directionProfile_apply]
      exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) c
    have hz (z : (Space d)) : K c z z=0 := by
      apply norm_le_zero_iff.mp
      simpa using cubic_diagonal_norm_bound c 0 le_rfl hub z
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have h := hz (u+v)
    simp only [K_add_left,K_add_right,hz u,hz v,K_symm c v u,zero_add,add_zero] at h
    change K c u v=0
    simpa using (show (2:ℝ) • K c u v=0 by simpa [two_smul] using h)
  · rintro rfl
    obtain ⟨z,_,he,_⟩ := exists_maximizing_direction (0:(Cubic d))
    simpa [directionProfile_apply,K] using he

def StationaryMaximum (C : (Space d) → (Cubic d)) (p : (Space d)) : Prop :=
  ∃ z ∈ closedBall (0:(Space d)) 1, directionProfile z (C p)=amplitude (C p) ∧
    ∀ l : (Space d), directionProfile z (fderiv ℝ C p l)=0

theorem stationaryMaximum_of_amplitude_zero {C : (Space d) → (Cubic d)} {p : (Space d)} (ha : amplitude (C p)=0) :
    StationaryMaximum C p := by
  refine ⟨0,mem_closedBall_self zero_le_one,?_,?_⟩ <;> simp [ha,directionProfile_apply,K]

private theorem closed_exists_direction {X B I : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [CompactSpace B] (f g : X × B → ℝ) (w : I → X × B → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hw : ∀ l, Continuous (w l)) :
    IsClosed {x : X | ∃ z : B, f (x,z)=g (x,z) ∧ ∀ l, w l (x,z)=0} := by
  let active := {q : X × B | f q=g q}
  let still := ⋂ l : I, {q : X × B | w l q=0}
  have h₀ : IsClosed active := isClosed_eq hf hg
  have h₁ : IsClosed still := isClosed_iInter fun l ↦ isClosed_eq (hw l) continuous_const
  have heq : {x : X | ∃ z : B, f (x,z)=g (x,z) ∧ ∀ l, w l (x,z)=0} =
      Prod.fst '' (active ∩ still) := by
    ext x
    constructor
    · rintro ⟨z,hz,hs⟩
      exact ⟨(x,z),⟨hz,mem_iInter.mpr hs⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,⟨hz,hs⟩,rfl⟩
      change (x,z) ∈ (⋂ l : I, {q : X × B | w l q=0}) at hs
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hs
      exact ⟨z,hz,hs⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (h₀.inter h₁)

private theorem continuous_applied_profile {X : Type*} [TopologicalSpace X]
    {F : X → (Cubic d)} {Z : X → (Space d)} (hf : Continuous F) (hz : Continuous Z) :
    Continuous (fun x ↦ directionProfile (Z x) (F x)) := by
  let u : (Cubic d) × (Space d) → ℝ := fun p ↦ directionProfile p.2 p.1
  let v : X → (Cubic d) × (Space d) := fun x ↦ (F x,Z x)
  have hu : Continuous u := continuous_directionProfile (d := d)
  have hv : Continuous v := hf.prodMk hz
  exact Continuous.comp (g := u) (f := v) hu hv

theorem isClosed_stationaryMaximum {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) : IsClosed {p : Ω | StationaryMaximum C p} := by
  let B := closedBall (0:(Space d)) 1
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:(Space d)) 1)
  let f := fun q : Ω × B ↦ C (q.1 : (Space d))
  let j := fun q : Ω × B ↦ fderiv ℝ C (q.1 : (Space d))
  let z := fun q : Ω × B ↦ (q.2 : (Space d))
  have hf : Continuous f := hC.continuousOn.domRestrict.comp continuous_fst
  have hz : Continuous z := continuous_subtype_val.comp continuous_snd
  have hj₀ : ContinuousOn (fderiv ℝ C) Ω := fun p hp ↦
    ((hC.contDiffAt (hΩ.mem_nhds hp)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hj : Continuous j := hj₀.domRestrict.comp continuous_fst
  have hw (l : (Space d)) : Continuous (fun q : Ω × B ↦ directionProfile (z q) (j q l)) := by
    apply continuous_applied_profile (d := d) _ hz
    exact hj.clm_apply (continuous_const (y := l))
  have h := closed_exists_direction (fun q ↦ directionProfile (z q) (f q))
    (fun q ↦ amplitude (f q)) (fun l q ↦ directionProfile (z q) (j q l))
    (continuous_applied_profile (d := d) hf hz) ((continuous_amplitude (d := d)).comp hf) hw
  convert h using 1
  apply Set.ext
  intro p
  constructor
  · rintro ⟨v,hv,hm,hs⟩
    exact ⟨⟨v,hv⟩,hm,hs⟩
  · rintro ⟨v,hm,hs⟩
    exact ⟨v,v.property,hm,hs⟩

theorem amplitude_constant_of_dense_stationaryMaximum {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hd : Dense {p : Ω | StationaryMaximum C p}) :
    ∃ a : ℝ, ∀ p ∈ Ω, amplitude (C p)=a := by
  have hall := (isClosed_stationaryMaximum hΩ hC).closure_eq.symm.trans hd.closure_eq
  apply constant_of_stationary_supports hΩ hc (continuous_amplitude.comp_continuousOn hC.continuousOn)
  intro p hp
  obtain ⟨z,hz,he,hs⟩ : StationaryMaximum C p := by
    change (⟨p,hp⟩ : Ω) ∈ {q : Ω | StationaryMaximum C q}
    rw [hall]
    trivial
  refine ⟨fun q ↦ directionProfile z (C q),?_,he,fun q _ ↦ directionProfile_le_amplitude hz (C q)⟩
  have h := (directionProfile z).hasFDerivAt.comp p
    ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have heq : (directionProfile z).comp (fderiv ℝ C p)=0 := ContinuousLinearMap.ext hs
  rwa [heq] at h

end EuclideanMidpointRigidity

end
end


noncomputable section
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
open EuclideanMidpointRigidity (Cubic amplitude directionProfile directionProfile_apply
  StationaryMaximum amplitude_constant_of_dense_stationaryMaximum amplitude_eq_zero_iff amplitude_nonneg)

namespace MidpointCatalogBridge

/-- On a dense set, one maximizing direction has stationary cubic evaluation in every
spatial direction. All measurements use the registered connection tensor. -/
def DenseStationaryAmplitude : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ B Ω →
    (∀ x ∈ Ω, CubicSymmetric (B x)) → MidpointInvariant Ω B →
    Dense {p : Ω | ∃ z ∈ closedBall (0 : Space d) 1,
      inner ℝ (B p z z) z = sSup ((fun w : Space d ↦ inner ℝ (B p w w) w) '' closedBall 0 1) ∧
      ∀ v : Space d, inner ℝ ((fderiv ℝ B p v) z z) z = 0}

private def amplitudeTensorValue (d : ℕ) : Cubic d →L[ℝ] ConnectionTensor d := by
  haveI : FiniteDimensional ℝ (Cubic d) :=
    FiniteDimensional.finiteDimensional_submodule (K := ℝ)
      (V := Space d →L[ℝ] Space d →L[ℝ] Space d) (EuclideanMidpointRigidity.cubicSubspace d)
  let T : Cubic d →ₗ[ℝ] ConnectionTensor d :=
    { toFun := fun c ↦ c.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact T.toContinuousLinearMap

theorem amplitude_dichotomy_of_dense_stationary :
    DenseStationaryAmplitude → OMA.R_arxiv_2609_07551_R1.H1 := by
  intro stationary d Ω B hΩ conn hB symm midpoint
  obtain ⟨C,hC,agree⟩ := smooth_lift (EuclideanMidpointRigidity.cubicSubspace d) hB
    (fun x hx ↦ symmetric_tensor (symm x hx))
  have derivative (x : Space d) (hx : x ∈ Ω) (v : Space d) :
      ((fderiv ℝ C x v : Cubic d) : ConnectionTensor d) = fderiv ℝ B x v := by
    have hd := ((hC.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have he := (amplitudeTensorValue d).hasFDerivAt.comp x hd
    have ev : B =ᶠ[𝓝 x] (amplitudeTensorValue d) ∘ C :=
      (hΩ.mem_nhds hx).mono fun y hy ↦ (agree y hy).symm
    exact DFunLike.congr_fun ((he.congr_of_eventuallyEq ev).fderiv.symm) v
  have level (x : Space d) (hx : x ∈ Ω) : amplitude (C x) =
      sSup ((fun w : Space d ↦ inner ℝ (B x w w) w) '' closedBall 0 1) := by
    simp only [amplitude, directionProfile_apply, EuclideanMidpointRigidity.K, agree x hx]
  have dense : Dense {p : Ω | StationaryMaximum C p} := by
    apply (stationary d Ω B hΩ conn hB symm midpoint).mono
    rintro p ⟨z,hz,hm,hs⟩
    refine ⟨z,hz,?_,?_⟩
    · rw [directionProfile_apply,level _ p.property]
      change inner ℝ ((C p : ConnectionTensor d) z z) z = _
      rw [agree _ p.property]
      exact hm
    · intro v
      rw [directionProfile_apply]
      change inner ℝ (((fderiv ℝ C p v : Cubic d) : ConnectionTensor d) z z) z = 0
      rw [derivative _ p.property v]
      exact hs v
  obtain ⟨a,constant⟩ := amplitude_constant_of_dense_stationaryMaximum hΩ conn.isPreconnected hC dense
  by_cases positive : 0 < a
  · exact Or.inr ⟨a,positive,fun x hx ↦ (level x hx).symm.trans (constant x hx)⟩
  · apply Or.inl
    intro x hx
    have zero : amplitude (C x) = 0 :=
      le_antisymm ((constant x hx).le.trans (le_of_not_gt positive)) (amplitude_nonneg _)
    exact (agree x hx).symm.trans (congrArg Subtype.val ((amplitude_eq_zero_iff _).mp zero))

end MidpointCatalogBridge
end
