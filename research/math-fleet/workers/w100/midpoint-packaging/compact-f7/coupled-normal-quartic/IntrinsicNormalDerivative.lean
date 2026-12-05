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
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem hasDerivAt_K {C : ℝ → (Cubic d)} {u v : ℝ → (Space d)} {t : ℝ} {C' : (Cubic d)} {u' v' : (Space d)}
    (hc : HasDerivAt C C' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ K (C s) (u s) (v s))
      (K C' (u t) (v t) + K (C t) u' (v t) + K (C t) (u t) v') t := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (x := C t) inc
  have hc' : HasDerivAt (inc ∘ C) (inc C') t :=
    HasFDerivAt.comp_hasDerivAt («E» := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (F := (Cubic d)) t hinc hc
  exact ((hc'.clm_apply hu).clm_apply hv)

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

theorem exists_unit_max_of_pos {c : (Cubic d)} (ha : 0 < amplitude c) :
    ∃ e : (Space d), ‖e‖=1 ∧ directionProfile e c=amplitude c := by
  obtain ⟨w,hw,he,_⟩ := exists_maximizing_direction c
  have hw₁ : ‖w‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hw
  have hw₀ : w≠0 := by
    rintro rfl
    simp [directionProfile_apply,K] at he
    linarith
  let e := ‖w‖⁻¹ • w
  have hpos := norm_pos_iff.mpr hw₀
  have hen : ‖e‖=1 := by simp [e,norm_smul,hpos.ne']
  have hre : ‖w‖ • e=w := by simp [e,smul_smul,hpos.ne']
  have hsc : directionProfile w c=‖w‖^3 * directionProfile e c := by
    conv_lhs => rw [← hre,directionProfile_apply,K_smul_left,K_smul_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right]
    rw [directionProfile_apply]
    ring
  have hle := directionProfile_le_amplitude (z := e) (by simp [mem_closedBall,dist_zero_right,hen]) c
  have hge : 1 ≤ ‖w‖^3 := by
    apply le_of_mul_le_mul_right (a := amplitude c) _ ha
    calc
      1*amplitude c = ‖w‖^3*directionProfile e c := by rw [one_mul,← hsc,← he]
      _ ≤ ‖w‖^3*amplitude c := mul_le_mul_of_nonneg_left hle (by positivity)
  have hone : ‖w‖=1 := by
    by_contra hn
    exact (not_lt_of_ge hge) (pow_lt_one₀ hpos.le (lt_of_le_of_ne hw₁ hn) (by decide))
  exact ⟨w,hone,he.symm⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem critical_of_fixed_maximum {C : Cubic d} {z : (Space d)} {a : ℝ} (ha : 0< a) (hC : amplitude C=a)
    (hu : ‖z‖=1) (hm : directionProfile z C=a) : K C z z=a • z := by
  apply maximizing_axis_product ha.le _ hu ((directionProfile_apply z C).symm.trans hm)
  intro v hv
  rw [← directionProfile_apply,← hC]
  exact directionProfile_le_amplitude (by simp [Metric.mem_closedBall,dist_zero_right,hv]) _

end EuclideanMidpointRigidity

end
end


noncomputable section
open Set Filter
open scoped InnerProductSpace Topology
namespace EuclideanMidpointRigidity.CoupledNormal

variable {d : ℕ}

private theorem zero_product (x y : Space d) : K (0 : Cubic d) x y = 0 := rfl

private theorem zero_argument (c : Cubic d) (x : Space d) : K c x 0 = 0 := by
  simp [K]

private theorem square_derivative (c : Cubic d) {γ : ℝ → Space d} {v w : Space d}
    (dγ : HasDerivAt γ w 0) (atZero : γ 0 = v) :
    HasDerivAt (fun s ↦ K c (γ s) (γ s)) ((2 : ℝ) • K c v w) 0 := by
  simpa only [atZero, zero_product, zero_add, K_symm c w v, two_smul]
    using hasDerivAt_K (hasDerivAt_const 0 c) dγ dγ

private theorem cubic_zero_first_coefficient (c b : Cubic d)
    (zero : ∀ u : Space d, K c u (K b u u) = 0) (v w : Space d) :
    K c w (K b v v) + (2 : ℝ) • K c v (K b v w) = 0 := by
  let γ := fun t : ℝ ↦ v + t • w
  have atZero : γ 0 = v := by simp [γ]
  have dγ : HasDerivAt γ w 0 := by
    simpa only [γ, one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have h := hasDerivAt_K (hasDerivAt_const 0 c) dγ (square_derivative b dγ atZero)
  have hzero : HasDerivAt (fun s ↦ K c (γ s) (K b (γ s) (γ s))) 0 0 :=
    (hasDerivAt_const 0 (0 : Space d)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ zero (γ s))
  simpa only [atZero, zero_product, zero_add, K_smul_right] using h.unique hzero

/-- If the normal map vanishes, the active-output quartic has no nonzero symmetric
intrinsic normal derivative for a cubic whose products span the active space. -/
theorem intrinsic_derivative_zero (c b : Cubic d)
    (nondegenerate : ∀ v : Space d, (∀ w, K c v w = 0) → v = 0)
    (active : ∀ u : Space d,
      (2 : ℝ) • K c u (K b u u) - (4 : ℝ) • K b u (K c u u) = 0) : b = 0 := by
  have orth (u : Space d) : ⟪K b u u, K c u u⟫_ℝ = 0 := by
    have eq := congrArg (fun y : Space d ↦ ⟪y,u⟫_ℝ) (active u)
    have first : ⟪K c u (K b u u), u⟫_ℝ = ⟪K b u u, K c u u⟫_ℝ :=
      K_selfAdjoint c u _ _
    have second : ⟪K b u (K c u u), u⟫_ℝ = ⟪K b u u, K c u u⟫_ℝ :=
      (K_selfAdjoint b u _ _).trans (real_inner_comm _ _)
    simp only [inner_sub_left, real_inner_smul_left, zero_inner, first, second] at eq
    linarith
  have sumZero (v : Space d) : K c v (K b v v) + K b v (K c v v) = 0 := by
    apply ext_inner_right ℝ
    intro w
    let γ := fun t : ℝ ↦ v + t • w
    have atZero : γ 0 = v := by simp [γ]
    have dγ : HasDerivAt γ w 0 := by
      simpa only [γ,one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have dInner := (square_derivative b dγ atZero).inner ℝ (square_derivative c dγ atZero)
    have hzero : HasDerivAt (fun s ↦ ⟪K b (γ s) (γ s), K c (γ s) (γ s)⟫_ℝ) 0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ orth (γ s))
    have eq := dInner.unique hzero
    have first : ⟪K b v w,K c v v⟫_ℝ = ⟪K b v (K c v v),w⟫_ℝ :=
      (K_selfAdjoint b v w _).trans (real_inner_comm _ _)
    have second : ⟪K b v v,K c v w⟫_ℝ = ⟪K c v (K b v v),w⟫_ℝ :=
      (K_selfAdjoint c v _ w).symm
    simp only [atZero, real_inner_smul_left, real_inner_smul_right, first, second] at eq
    simp only [inner_add_left, zero_inner]
    linarith
  have twins (v : Space d) : K c v (K b v v) = 0 ∧ K b v (K c v v) = 0 := by
    have first : K c v (K b v v) = 0 := by
      apply ext_inner_right ℝ
      intro w
      have ha := congrArg (fun y : Space d ↦ ⟪y,w⟫_ℝ) (active v)
      have hs := congrArg (fun y : Space d ↦ ⟪y,w⟫_ℝ) (sumZero v)
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, zero_inner] at ha hs ⊢
      linarith
    exact ⟨first, by simpa only [first,zero_add] using sumZero v⟩
  by_contra nonzero
  have positive : 0 < amplitude b :=
    lt_of_le_of_ne (amplitude_nonneg b) (fun h ↦ nonzero ((amplitude_eq_zero_iff b).mp h.symm))
  obtain ⟨v,unit,maximum⟩ := exists_unit_max_of_pos positive
  have eigen := critical_of_fixed_maximum positive rfl unit maximum
  have root : K c v v = 0 := by
    have scaled : amplitude b • K c v v = 0 := by
      simpa only [eigen, K_smul_right] using (twins v).1
    exact (smul_eq_zero.mp scaled).resolve_left positive.ne'
  have ea (w : Space d) : K b v (K c v w) = 0 := by
    have diff := cubic_zero_first_coefficient b c (fun u ↦ (twins u).2) v w
    have scaled : (2:ℝ) • K b v (K c v w) = 0 := by
      simpa only [root, zero_argument, zero_add] using diff
    exact (smul_eq_zero.mp scaled).resolve_left (by norm_num)
  have ae (w : Space d) : K c v (K b v w) = 0 := by
    apply ext_inner_right ℝ
    intro z
    rw [K_selfAdjoint c, K_selfAdjoint b, ea, inner_zero_right, zero_inner]
  have annihilates (w : Space d) : K c v w = 0 := by
    have diff := cubic_zero_first_coefficient c b (fun u ↦ (twins u).1) v w
    have scaled : amplitude b • K c w v = 0 := by
      simpa only [eigen,K_smul_right,ae,smul_zero,add_zero] using diff
    exact (K_symm c v w).trans ((smul_eq_zero.mp scaled).resolve_left positive.ne')
  have hv := nondegenerate v annihilates
  rw [hv,norm_zero] at unit
  exact zero_ne_one unit

end EuclideanMidpointRigidity.CoupledNormal
end

#print axioms EuclideanMidpointRigidity.CoupledNormal.intrinsic_derivative_zero
