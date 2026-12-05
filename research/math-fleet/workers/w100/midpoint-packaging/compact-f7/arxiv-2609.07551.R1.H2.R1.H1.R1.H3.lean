import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H1_R1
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

section

end

variable {d : ℕ}

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

theorem K_selfAdjoint (c : (Cubic d)) (u v w : (Space d)) :
    ⟪K c u v, w⟫_ℝ = ⟪v, K c u w⟫_ℝ := c.property.2 u v w

@[simp] theorem K_sub_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c - a) u v = K c u v - K a u v := rfl

@[simp] theorem K_neg_coeff (c : (Cubic d)) (u v : (Space d)) : K (-c) u v = -K c u v := rfl

@[simp] theorem K_smul_coeff (r : ℝ) (c : (Cubic d)) (u v : (Space d)) :
    K (r • c) u v = r • K c u v := rfl

@[simp] theorem K_add_right (c : (Cubic d)) (u v w : (Space d)) :
    K c u (v + w) = K c u v + K c u w := by simp [K]

@[simp] theorem K_smul_right (c : (Cubic d)) (r : ℝ) (u v : (Space d)) :
    K c u (r • v) = r • K c u v := by simp [K]

@[simp] theorem K_neg_left (c : (Cubic d)) (u v : (Space d)) : K c (-u) v = -K c u v := by simp [K]

@[simp] theorem K_neg_right (c : (Cubic d)) (u v : (Space d)) : K c u (-v) = -K c u v := by simp [K]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity

open Set MeasureTheory
open scoped Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem dirichlet_unique (x v : ℝ → V)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v 0 t)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x t = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm
    (dirichlet_position_bound x v (fun _ ↦ 0) 0 hx hv (by simp) hx0 hx1 t ht)
    (norm_nonneg _)

end EuclideanMidpointRigidity
end

section

open Set MeasureTheory

noncomputable section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

end EuclideanMidpointRigidity
end
end

section

open Set Metric

namespace EuclideanMidpointRigidity
variable {d : ℕ}

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped NNReal

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

noncomputable section

section PathContraction

variable {T V W : Type*} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

end PathContraction

def bvpPosition (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  P + t • (Q-P) + greenPosition a t

def bvpVelocity (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  Q-P + greenVelocity a t

@[simp] theorem bvpPosition_zero (P Q : (Space dim)) (a : (AccelerationCurve dim)) :
    bvpPosition P Q a 0 = P := by simp [bvpPosition]

@[simp] theorem bvpPosition_one (P Q : (Space dim)) (a : (AccelerationCurve dim)) :
    bvpPosition P Q a 1 = Q := by simp [bvpPosition]

theorem hasDerivAt_bvpPosition (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (bvpPosition P Q a) (bvpVelocity P Q a t) t := by
  unfold bvpPosition bvpVelocity
  simpa only [id_eq, zero_add, one_smul] using
    ((hasDerivAt_const t P).fun_add ((hasDerivAt_id t).smul_const (Q-P))).fun_add
      (hasDerivAt_greenPosition a t)

theorem hasDerivAt_bvpVelocity (P Q : (Space dim)) (a : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (bvpVelocity P Q a) (pathExtend a t) t := by
  unfold bvpVelocity
  simpa only [zero_add] using
    (hasDerivAt_const t (Q-P)).fun_add (hasDerivAt_greenVelocity a t)

end
end EuclideanMidpointRigidity
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem contract_obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) :
    ⟪obstruction c J h, h⟫_ℝ =
      5 * ⟪K (J (K c h h)) h h, h⟫_ℝ - 2 * ⟪K c h h, K (J h) h h⟫_ℝ := by
  simp only [obstruction, inner_sub_left, inner_add_left, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left]
  rw [K_selfAdjoint c h (K (J h) h h) h,
      K_selfAdjoint (J h) h (K c h h) h, real_inner_comm (K (J h) h h) (K c h h)]
  push_cast
  ring

theorem critical_axis_eigenrelation {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e = a • e) (hE : obstruction c J e = 0) :
    (2 : ℝ) • K c e (K (J e) e e) + a • K (J e) e e = 0 := by
  simp only [obstruction, he, map_smul, K_smul_coeff, K_smul_right] at hE
  linear_combination (norm := module) hE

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

private theorem triangular_pair (c : (Cubic d)) (e v : (Space d)) :
    ⟪K c v e, e⟫_ℝ = ⟪K c e e, v⟫_ℝ := by
  rw [K_symm c v e, K_selfAdjoint, real_inner_comm]

theorem critical_axis_test_relation {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e = a • e) (hE : ∀ h, obstruction c J h = 0) (v : (Space d)) :
    let U := K (J e) e e
    let g := fun l ↦ ⟪K (J l) e e, e⟫_ℝ
    11*a*⟪U,v⟫_ℝ - 4*⟪K c e v,U⟫_ℝ + 10*g (K c e v) - 2*a*g v = 0 := by
  let y := fun t : ℝ ↦ e + t • v
  have hy : HasDerivAt y v 0 := by
    simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add e
  have hy0 : y 0 = e := by simp [y]
  let q := fun t ↦ K c (y t) (y t)
  let u := fun t ↦ K (J (y t)) (y t) (y t)
  have hq : HasDerivAt q ((2 : ℝ) • K c e v) 0 := by
    convert! hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hy using 1
    simp only [hy0, K_symm c v e, two_smul]
    simp [K]
  have hq0 : q 0 = a • e := by simp [q, hy0, he]
  have hu : HasDerivAt u
      (K (J v) e e + K (J e) v e + K (J e) e v) 0 := by
    simpa only [u, Function.comp_apply, hy0] using
      (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hy) hy hy)
  let s := fun t ↦ ⟪K (J (q t)) (y t) (y t), y t⟫_ℝ
  have hs := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hq) hy hy).inner ℝ hy
  have ht := hq.inner ℝ hu
  have hdiff := (hs.const_mul 5).sub (ht.const_mul 2)
  have hzero : (fun t ↦ 5*s t - 2*⟪q t,u t⟫_ℝ) = fun _ ↦ (0:ℝ) := by
    funext t
    change 5*⟪K (J (K c (y t) (y t))) (y t) (y t), y t⟫_ℝ -
      2*⟪K c (y t) (y t), K (J (y t)) (y t) (y t)⟫_ℝ = 0
    rw [← contract_obstruction, hE, inner_zero_left]
  have hz : HasDerivAt (fun t ↦ 5*s t - 2*⟪q t,u t⟫_ℝ) 0 0 := by
    rw [hzero]
    exact hasDerivAt_const _ _
  have hval := hdiff.unique hz
  dsimp only
  simp only [Function.comp_apply, hy0, hq0, u, K_smul_coeff, map_smul, inner_add_left,
    inner_add_right, real_inner_smul_left, K_symm (J e) e v,
    triangular_pair] at hval
  rw [real_inner_comm (K (J v) e e) e, real_inner_comm (K (J e) v e) e,
    triangular_pair (J e) e v] at hval
  linarith only [hval]

theorem critical_axis_source {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (ha : a ≠ 0) (he : K c e e = a • e) (hE : ∀ h, obstruction c J h = 0) :
    let U := K (J e) e e
    7*⟪K (J U) e e,e⟫_ℝ = 13*⟪U,U⟫_ℝ := by
  let U := K (J e) e e
  have hu : (2 : ℝ) • K c e U + a • U = 0 := critical_axis_eigenrelation he (hE e)
  have h₁ := congrArg (fun z : (Space d) ↦ ⟪z,U⟫_ℝ) hu
  have h₂ := congrArg (fun z : (Space d) ↦ ⟪K (J z) e e,e⟫_ℝ) hu
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h₁
  simp [inner_add_left, real_inner_smul_left, K] at h₂
  have ht := critical_axis_test_relation he hE U
  change 11*a*⟪U,U⟫_ℝ - 4*⟪K c e U,U⟫_ℝ +
    10*⟪K (J (K c e U)) e e,e⟫_ℝ - 2*a*⟪K (J U) e e,e⟫_ℝ = 0 at ht
  change 2*⟪K (J (K c e U)) e e,e⟫_ℝ + a*⟪K (J U) e e,e⟫_ℝ = 0 at h₂
  apply mul_left_cancel₀ ha
  change a*(7*⟪K (J U) e e,e⟫_ℝ) = a*(13*⟪U,U⟫_ℝ)
  linarith only [ht, h₁, h₂]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem norm_K_le_opNorm (c : Cubic d) (u v : (Space d)) :
    ‖K c u v‖ ≤ ‖c‖ * ‖u‖ * ‖v‖ :=
  ((c.val u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (c.val.le_opNorm u) (norm_nonneg v))

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def liftDefect (a : ℝ) (c : (Cubic d)) (e : (Space d)) : (Space d) := K c e e-a • e
def liftDefectRate (a : ℝ) (J : (Space d) →L[ℝ] (Cubic d)) (e v : (Space d)) : (Space d) :=
  (2*a)⁻¹ • ((4:ℝ) • K (J e) e v - (5:ℝ) • K (J v) e e)

theorem critical_lift_rate {a : ℝ} (ha : a≠0) {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)}
    (hE : obstruction c J e=0) :
    K (J e) e e + K c (liftStep a J e) e + K c e (liftStep a J e) - a • liftStep a J e =
      liftDefectRate a J e (liftDefect a c e) := by
  let U := K (J e) e e
  let v := liftDefect a c e
  let k : ℝ := (2*a)⁻¹
  have hk : 2*a*k=1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) ha)
  have hU : (1:ℝ) • U=(2*a*k) • U := by rw [hk]
  have h : (2:ℝ) • K c e U + a • U + (5:ℝ) • K (J v) e e - (4:ℝ) • K (J e) e v = 0 := by
    dsimp only [v,liftDefect,U]
    simp only [sub_eq_add_neg,map_add,map_neg,map_smul,K_add_coeff,K_neg_coeff,K_smul_coeff,
      K_add_right,K_neg_right,K_smul_right]
    simp only [obstruction,← Nat.cast_smul_eq_nsmul ℝ] at hE
    push_cast at hE
    linear_combination (norm := module) hE
  rw [K_symm c (liftStep a J e) e]
  change U + K c e (k • U) + K c e (k • U) - a • (k • U) =
    k • ((4:ℝ) • K (J e) e v - (5:ℝ) • K (J v) e e)
  simp only [K_smul_right]
  linear_combination (norm := module) k • h + hU

theorem norm_liftDefectRate (a : ℝ) (J : (Space d) →L[ℝ] (Cubic d)) (e v : (Space d)) :
    ‖liftDefectRate a J e v‖ ≤ (|(2*a)⁻¹| * (9*‖J‖*‖e‖^2))*‖v‖ := by
  have h₁ : ‖K (J e) e v‖ ≤ (‖J‖*‖e‖)*‖e‖*‖v‖ :=
    (norm_K_le_opNorm _ _ _).trans (by gcongr; exact J.le_opNorm e)
  have h₂ : ‖K (J v) e e‖ ≤ (‖J‖*‖v‖)*‖e‖*‖e‖ :=
    (norm_K_le_opNorm _ _ _).trans (by gcongr; exact J.le_opNorm v)
  rw [liftDefectRate,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |(2*a)⁻¹| * (‖(4:ℝ) • K (J e) e v‖+‖(5:ℝ) • K (J v) e e‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    _ ≤ |(2*a)⁻¹| * (4*((‖J‖*‖e‖)*‖e‖*‖v‖)+5*((‖J‖*‖v‖)*‖e‖*‖e‖)) := by
      simp only [norm_smul,Real.norm_ofNat]
      gcongr
    _ = _ := by ring

theorem critical_lift_preserves {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hE : ∀ x ∈ Ω, ∀ e, obstruction (C x) (fderiv ℝ C x) e=0)
    {a b₀ b₁ : ℝ} (ha : a≠0) (x e : ℝ → (Space d)) (hxΩ : MapsTo x (Icc b₀ b₁) Ω)
    (hx : ∀ t ∈ Icc b₀ b₁, HasDerivAt x (e t) t)
    (he : ∀ t ∈ Icc b₀ b₁, HasDerivAt e (liftStep a (fderiv ℝ C (x t)) (e t)) t)
    (hstart : K (C (x b₀)) (e b₀) (e b₀)=a • e b₀) :
    ∀ t ∈ Icc b₀ b₁, K (C (x t)) (e t) (e t)=a • e t := by
  let D := fun t ↦ liftDefect a (C (x t)) (e t)
  let J := fun t ↦ fderiv ℝ C (x t)
  let R := fun t ↦ liftDefectRate a (J t) (e t) (D t)
  have hD (t : ℝ) (ht : t ∈ Icc b₀ b₁) : HasDerivAt D (R t) t := by
    have hc := ((hC.contDiffAt (hΩ.mem_nhds (hxΩ ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hx t ht)
    have h := (hasDerivAt_K hc (he t ht) (he t ht)).fun_sub ((he t ht).fun_const_smul a)
    dsimp only [R,J,D]
    rw [← critical_lift_rate ha (hE (x t) (hxΩ ht) (e t))]
    exact h
  have hJ : ContinuousOn J (Icc b₀ b₁) := by
    intro t ht
    exact ((hC.contDiffAt (hΩ.mem_nhds (hxΩ ht))).continuousAt_fderiv (by simp)).comp_continuousWithinAt
      (hx t ht).continuousAt.continuousWithinAt
  have hec : ContinuousOn e (Icc b₀ b₁) := fun t ht ↦ (he t ht).continuousAt.continuousWithinAt
  have hbound : ContinuousOn (fun t ↦ |(2*a)⁻¹| * (9*‖J t‖*‖e t‖^2)) (Icc b₀ b₁) :=
    continuousOn_const.mul ((continuousOn_const.mul hJ.norm).mul (hec.norm.pow 2))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hbound
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := D) (f' := R) (K := B)
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hD t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show D b₀=0 from sub_eq_zero.mpr hstart) (by
      intro t ht
      have hb := (le_abs_self _).trans (hB t (Ico_subset_Icc_self ht))
      exact (norm_liftDefectRate a (J t) (e t) (D t)).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  exact fun t ht ↦ sub_eq_zero.mp (hz t ht)

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem critical_axial_orthogonal {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (ha : a≠0) (he : K c e e=a • e) (h₄ : obstruction c J e=0) :
    ⟪K (J e) e e,e⟫_ℝ =0 := by
  let U := K (J e) e e
  have h := congrArg (fun y : (Space d) ↦ ⟪y,e⟫_ℝ) (critical_axis_eigenrelation he h₄)
  change ⟪(2:ℝ) • K c e U + a • U,e⟫_ℝ = ⟪0,e⟫_ℝ at h
  simp only [inner_add_left,real_inner_smul_left,K_selfAdjoint,he,real_inner_smul_right,inner_zero_left] at h
  exact (mul_eq_zero.mp (show a*⟪U,e⟫_ℝ =0 by linarith only [h])).resolve_left ha

theorem hasDerivAt_critical_value {c : ℝ → (Cubic d)} {e : ℝ → (Space d)} {t a : ℝ} {c' : (Cubic d)} {e' : (Space d)}
    (hc : HasDerivAt c c' t) (he : HasDerivAt e e' t) (hunit : ∀ᶠ s in 𝓝 t, ‖e s‖=1)
    (hcrit : K (c t) (e t) (e t)=a • e t) :
    HasDerivAt (fun s ↦ ⟪K (c s) (e s) (e s),e s⟫_ℝ) ⟪K c' (e t) (e t),e t⟫_ℝ t := by
  have hs : ∀ᶠ s in 𝓝 t, ⟪e s,e s⟫_ℝ =1 := hunit.mono fun s h ↦ by
    rw [real_inner_self_eq_norm_sq,h,one_pow]
  have hd : HasDerivAt (fun s ↦ ⟪e s,e s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hs
  have htan := (he.inner ℝ he).unique hd
  have hcomm : ⟪e t,e'⟫_ℝ =⟪e',e t⟫_ℝ := real_inner_comm _ _
  have h₀ : ⟪e',e t⟫_ℝ =0 := by rw [hcomm] at htan; linarith
  have hcross : ⟪K (c t) (e t) e',e t⟫_ℝ =0 := by
    rw [K_selfAdjoint,hcrit,real_inner_smul_right,h₀,mul_zero]
  have h := (hasDerivAt_K hc he he).inner ℝ he
  simpa only [inner_add_left,K_symm (c t) e' (e t),hcross,hcrit,
    real_inner_smul_left,hcomm,h₀,mul_zero,add_zero,zero_add] using h

theorem critical_lift_speed {a b₀ b₁ : ℝ} (ha : a≠0) (c : ℝ → (Cubic d))
    (J : ℝ → (Space d) →L[ℝ] (Cubic d)) (e : ℝ → (Space d))
    (hcrit : ∀ t ∈ Icc b₀ b₁, K (c t) (e t) (e t)=a • e t)
    (hE : ∀ t ∈ Icc b₀ b₁, obstruction (c t) (J t) (e t)=0)
    (he : ∀ t ∈ Icc b₀ b₁, HasDerivAt e (liftStep a (J t) (e t)) t) :
    ∀ t ∈ Icc b₀ b₁, ‖e t‖=‖e b₀‖ := by
  let f := fun t ↦ ⟪e t,e t⟫_ℝ -⟪e b₀,e b₀⟫_ℝ
  have hdf (t : ℝ) (ht : t ∈ Icc b₀ b₁) : HasDerivAt f 0 t := by
    have h := critical_axial_orthogonal ha (hcrit t ht) (hE t ht)
    have h' : ⟪e t,K (J t (e t)) (e t) (e t)⟫_ℝ =0 := (real_inner_comm _ _).trans h
    simpa only [f,liftStep,real_inner_smul_left,real_inner_smul_right,h,h',mul_zero,add_zero] using
      (((he t ht).inner ℝ (he t ht)).sub_const ⟪e b₀,e b₀⟫_ℝ)
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := f) (f' := fun _ ↦ 0) (K := 0)
    (fun t ht ↦ (hdf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show f b₀=0 by simp [f]) (by simp)
  intro t ht
  have h := sub_eq_zero.mp (hz t ht)
  simp only [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (e t),norm_nonneg (e b₀)]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
open Set

variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}

end EuclideanMidpointRigidity
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem contDiffOn_sectionValue {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)}
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω) : ContDiffOn ℝ ∞ (sectionValue C e) Ω := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hi : ContDiffOn ℝ ∞ (inc ∘ C) Ω := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hinc hC
  exact ((hi.clm_apply he).clm_apply he).inner ℝ he

private theorem line_derivative (p l : (Space d)) : HasDerivAt (fun t : ℝ ↦ p+t • l) l 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p

theorem sectionValue_gradient {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω)
    (hunit : ∀ x ∈ Ω, ‖e x‖=1) {p : (Space d)} (hp : p ∈ Ω) {a : ℝ}
    (hc : K (C p) (e p) (e p)=a • e p) (l : (Space d)) :
    ⟪gradient (sectionValue C e) p,l⟫_ℝ = ⟪K (fderiv ℝ C p l) (e p) (e p),e p⟫_ℝ := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := line_derivative p l
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hd.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have dC := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have de := ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have hA := hasDerivAt_critical_value dC de (hnear.mono fun t ht ↦ hunit _ ht)
    (by simpa only [Function.comp_apply,h₀] using hc)
  have hF := (((contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  rw [inner_gradient_left]
  simpa only [Function.comp_apply,h₀] using hF.unique hA

theorem critical_section_differential {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (he : ContDiffOn ℝ ∞ e Ω)
    (hc : ∀ x ∈ Ω, K (C x) (e x) (e x)=sectionValue C e x • e x)
    {p : (Space d)} (hp : p ∈ Ω) (l : (Space d)) :
    sectionValue C e p • fderiv ℝ e p l - (2:ℝ) • K (C p) (e p) (fderiv ℝ e p l) =
      K (fderiv ℝ C p l) (e p) (e p) - (fderiv ℝ (sectionValue C e) p l) • e p := by
  let line := fun t : ℝ ↦ p+t • l
  have h₀ : line 0=p := by simp [line]
  have hd : HasDerivAt line l 0 := line_derivative p l
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ Ω := hd.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have dC := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have de := ((he.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd h₀.symm
  have dA := (((contDiffOn_sectionValue hC he).contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have lhs := hasDerivAt_K dC de de
  have rhs := dA.smul de
  have h := lhs.unique (rhs.congr_of_eventuallyEq (hnear.mono fun t ht ↦ hc _ ht))
  simp only [Function.comp_apply,h₀,K_symm (C p) (fderiv ℝ e p l) (e p)] at h
  linear_combination (norm := module) -h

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

theorem continuous_directionProfile :
    Continuous (fun p : (Cubic d) × (Space d) ↦ directionProfile p.2 p.1) := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have h : Continuous (fun p : (Cubic d) × (Space d) ↦ inc p.1) := inc.continuous.comp continuous_fst
  simp only [directionProfile_apply]
  exact ((h.clm_apply continuous_snd).clm_apply continuous_snd).inner continuous_snd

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

theorem amplitude_eq_of_unit_max {c : (Cubic d)} {z : (Space d)} (hz : ‖z‖=1) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ w : (Space d), ‖w‖=1 → ⟪K c w w,w⟫_ℝ ≤ a) (he : ⟪K c z z,z⟫_ℝ =a) :
    amplitude c=a := by
  obtain ⟨w,hw,hw',_⟩ := exists_maximizing_direction c
  have hw₁ : ‖w‖ ≤ 1 := by simpa [mem_closedBall,dist_zero_right] using hw
  have hnorm := cubic_diagonal_norm_bound c a ha hm w
  apply le_antisymm
  · rw [hw',directionProfile_apply]
    calc
      _ ≤ ‖K c w w‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ (a * ‖w‖^2) * ‖w‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ ≤ a := by
        have hpow : ‖w‖^3 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw₁
        nlinarith only [mul_le_mul_of_nonneg_left hpow ha]
  · rw [← he,← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) c

end EuclideanMidpointRigidity

end
end

section

open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem smooth_implicit_patch {f : E × F → G} {O : Set (E × F)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hinv : ∀ v ∈ O, (fderiv ℝ f v ∘L .inr ℝ E F).IsInvertible)
    {u : E × F} (hu : u ∈ O) :
    ∃ (V : Set E) (D : Set (E × F)) (s : E → F), IsOpen V ∧ IsOpen D ∧ u ∈ D ∧
      ContDiffOn ℝ ∞ s V ∧ (∀ x ∈ V, f (x,s x)=f u) ∧
      ∀ y ∈ D, y.1 ∈ V ∧ (f y=f u → s y.1=y.2) := by
  have hc := hf.contDiffAt (hO.mem_nhds hu)
  have h₁ : (∞ : ℕ∞ω)≠0 := by decide
  let s := hc.implicitFunction h₁ (hinv u hu)
  have hs : s u.1=u.2 := hc.implicitFunction_apply_self h₁ _
  have hsc : ContDiffAt ℝ ∞ s u.1 := hc.contDiffAt_implicitFunction h₁ _
  have hgraph : Tendsto (fun x ↦ (x,s x)) (𝓝 u.1) (𝓝 u) := by
    simpa only [id_eq,hs,Prod.mk.eta] using (tendsto_id (x := 𝓝 u.1)).prodMk_nhds hsc.continuousAt
  obtain ⟨D,hD,hDo,huD⟩ := mem_nhds_iff.mp (hc.eventually_apply_eq_iff_implicitFunction h₁ (hinv u hu))
  have hnear : ∀ᶠ x in 𝓝 u.1, (x,s x) ∈ O ∩ D ∧ f (x,s x)=f u :=
    (hgraph.eventually ((hO.inter hDo).mem_nhds ⟨hu,huD⟩)).and
      (hc.eventually_apply_implicitFunction h₁ (hinv u hu))
  obtain ⟨V,hV,hVo,huV⟩ := mem_nhds_iff.mp hnear
  refine ⟨V,D ∩ Prod.fst ⁻¹' V,s,hVo,hDo.inter (hVo.preimage continuous_fst),⟨huD,huV⟩,?_,
    fun x hx ↦ (hV hx).2,?_⟩
  · intro x hx
    let v := (x,s x)
    have hvO : v ∈ O := (hV hx).1.1
    have hvD : v ∈ D := (hV hx).1.2
    have hcv := hf.contDiffAt (hO.mem_nhds hvO)
    let g := hcv.implicitFunction h₁ (hinv v hvO)
    have hgs : g x=s x := hcv.implicitFunction_apply_self h₁ _
    have hgc : ContDiffAt ℝ ∞ g x := hcv.contDiffAt_implicitFunction h₁ _
    have ht : Tendsto (fun y ↦ (y,g y)) (𝓝 x) (𝓝 v) := by
      simpa only [id_eq,hgs,v] using (tendsto_id (x := 𝓝 x)).prodMk_nhds hgc.continuousAt
    apply ContDiffAt.contDiffWithinAt
    apply hgc.congr_of_eventuallyEq
    filter_upwards [ht.eventually (hDo.mem_nhds hvD),
      hcv.eventually_apply_implicitFunction h₁ (hinv v hvO)] with y hy he
    exact (hD hy).mp (he.trans (hV hx).2)
  · intro y hy
    exact ⟨hy.2,(hD hy.1).mp⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smooth_spatial_inverse {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) (hinv : (fderiv ℝ f p).IsInvertible) :
    ∃ (V : Set F) (r : F → E), IsOpen V ∧ f p ∈ V ∧ r (f p)=p ∧ ContDiffOn ℝ ∞ r V ∧
      ∀ q ∈ V, r q ∈ W ∧ f (r q)=q ∧ (fderiv ℝ f (r q)).IsInvertible := by
  let W' := W ∩ fderiv ℝ f ⁻¹' {T : E →L[ℝ] F | T.IsInvertible}
  have hW' : IsOpen W' := (hf.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW
    ContinuousLinearEquiv.isOpen
  let O := (univ : Set F) ×ˢ W'
  have hO : IsOpen O := isOpen_univ.prod hW'
  let G := fun v : F × E ↦ f v.2-v.1
  have hmaps : MapsTo (Prod.snd : F × E → E) O W := fun v hv ↦ hv.2.1
  have hg : ContDiffOn ℝ ∞ G O :=
    (hf.comp contDiffOn_snd hmaps).sub contDiffOn_fst
  have hreg (v : F × E) (hv : v ∈ O) : (fderiv ℝ G v ∘L .inr ℝ F E).IsInvertible := by
    have hcomp := ((hg.contDiffAt (hO.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt.comp
      v.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 v.2)
    have hd := ((hf.contDiffAt (hW.mem_nhds hv.2.1)).differentiableAt (by simp)).hasFDerivAt.sub_const v.1
    have he : fderiv ℝ G v ∘L .inr ℝ F E=fderiv ℝ f v.2 := hcomp.unique hd
    exact he ▸ hv.2.2
  have hbase : (f p,p) ∈ O := ⟨trivial,hp,hinv⟩
  obtain ⟨V,D,r,hV,_,hD,hr,hsol,hgraph⟩ := smooth_implicit_patch hO hg hreg hbase
  obtain ⟨hpV,hrp⟩ := hgraph (f p,p) hD
  have he : r (f p)=p := hrp rfl
  let U := V ∩ r ⁻¹' W'
  have hU : IsOpen U := hr.continuousOn.isOpen_inter_preimage hV hW'
  refine ⟨U,r,hU,⟨hpV,by change r (f p) ∈ W'; rw [he]; exact hbase.2⟩,he,hr.mono inter_subset_left,?_⟩
  intro q hq
  refine ⟨hq.2.1,?_,hq.2.2⟩
  have h := hsol q hq.1
  change f (r q)-q=f p-f p at h
  exact sub_eq_zero.mp (h.trans (sub_self _))

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem iteratedDeriv_spatial_line {Ω : Set U} {f : U → V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (p v : U) (t : ℝ) (ht : p+t • v ∈ Ω) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ ↦ f (p+s • v)) t =
      iteratedFDeriv ℝ k f (p+t • v) (fun _ ↦ v) := by
  let A := (fun y : U ↦ p+y) ⁻¹' Ω
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hA : IsOpen A := hΩ.preimage (continuous_const.add continuous_id)
  have hB : IsOpen (L ⁻¹' A) := hA.preimage L.continuous
  have hshift : ContDiffOn ℝ ∞ (fun y : U ↦ f (p+y)) A :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hx ↦ hx)
  have hcomp := L.iteratedFDerivWithin_comp_right hshift hA.uniqueDiffOn hB.uniqueDiffOn
    (show L t ∈ A from ht) (i := k) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl k)
  rw [iteratedFDerivWithin_of_isOpen k hB (show t ∈ L ⁻¹' A from ht),
    iteratedFDerivWithin_of_isOpen k hA (show L t ∈ A from ht),
    iteratedFDeriv_comp_add_left] at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change (iteratedFDeriv ℝ k ((fun y : U ↦ f (p+y)) ∘ L) t) (fun _ ↦ (1:ℝ)) = _
  rw [hcomp]
  simp [L]

def spatialTaylor (f : U → V) (n : ℕ) (p v : U) : V :=
  ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹) •
    iteratedFDeriv ℝ k f p (fun _ ↦ v)

theorem exists_spatialTaylor_bound {Ω : Set U} {f : U → V} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {p : U} (hp : p ∈ Ω) (n : ℕ) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 ≤ M ∧ ∀ v : U, ‖v‖ < ρ →
      ‖f (p+v) - spatialTaylor f n p v‖ ≤ M*‖v‖^(n+1) := by
  let M := ‖iteratedFDeriv ℝ (n+1) f p‖+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have horder : (n : WithTop ℕ∞) + 1 ≤ ∞ := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl (n+1))
  have hcont := (hf.contDiffAt (hΩ.mem_nhds hp)).continuousAt_iteratedFDeriv
    (k := n+1) (by simpa only [Nat.cast_add, Nat.cast_one] using horder)
  have hb : ∀ᶠ x in 𝓝 p, ‖iteratedFDeriv ℝ (n+1) f x‖ < M :=
    hcont.norm (Iio_mem_nhds (show ‖iteratedFDeriv ℝ (n+1) f p‖ < M by dsimp [M]; linarith))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩ.mem_nhds hp) hb)
  refine ⟨ρ,M/(n.factorial:ℝ),hρ,by positivity,?_⟩
  intro v hv
  let line := fun t : ℝ ↦ p+t • v
  let F := f ∘ line
  have hseg {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : line t ∈ ball p ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [line, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  have hF {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ F t :=
    (hf.contDiffAt (hΩ.mem_nhds (hball (hseg ht)).1)).comp t
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  have heval (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      iteratedDerivWithin k F (Icc (0:ℝ) 1) t =
        iteratedFDeriv ℝ k f (line t) (fun _ ↦ v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hF ht).of_le (m := (k : ℕ)) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl k)) ht]
    exact iteratedDeriv_spatial_line hΩ hf p v t (hball (hseg ht)).1 k
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (n+1) F (Icc (0:ℝ) 1) t‖ ≤ M*‖v‖^(n+1) := by
    rw [heval _ ht]
    have h := (iteratedFDeriv ℝ (n+1) f (line t)).le_opNorm (fun _ ↦ v)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hball (hseg ht)).2.le (by positivity))
  have hT := taylor_mean_remainder_bound (n := n) (show (0:ℝ) ≤ 1 from zero_le_one)
    (fun t (ht : t ∈ Icc (0:ℝ) 1) ↦ ((hF ht).of_le horder).contDiffWithinAt)
    (show (1:ℝ) ∈ Icc 0 1 by simp) hder
  rw [taylor_within_apply] at hT
  simp only [sub_zero, one_pow, mul_one, heval _ (show (0:ℝ) ∈ Icc 0 1 by simp),
    F, Function.comp_apply, line, zero_smul, one_smul, add_zero] at hT
  unfold spatialTaylor
  convert hT using 1
  ring

end EuclideanMidpointRigidity
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem symmetricPart_apply {n : ℕ} (B : SpatialForm U V n) (v : Fin n → U) :
    symmetricPart B v = (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin n), B (v ∘ σ) := by
  classical
  simp [symmetricPart, ContinuousMultilinearMap.domDomCongr_apply, Function.comp_def]

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity.Jet

section Evaluation
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

end Evaluation
end EuclideanMidpointRigidity.Jet
end

section

namespace EuclideanMidpointRigidity.Jet

end EuclideanMidpointRigidity.Jet
end

section

noncomputable section
namespace EuclideanMidpointRigidity.Jet

variable {d : ℕ}
end EuclideanMidpointRigidity.Jet
end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

def chordDensity (h t : ℝ) := Real.exp (-h)+t*(Real.exp h-Real.exp (-h))
def chordParameter (h t : ℝ) := Real.log (chordDensity h t)
def chordSpeed (h t : ℝ) := (Real.exp h-Real.exp (-h))/chordDensity h t

theorem chordDensity_bounds {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    Real.exp (-h)≤ chordDensity h t ∧ chordDensity h t≤ Real.exp h := by
  have he : Real.exp (-h)≤ Real.exp h := Real.exp_le_exp.mpr (by linarith)
  dsimp only [chordDensity]
  constructor
  · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr he)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr he)]

theorem chordParameter_bounds {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    -h≤ chordParameter h t ∧ chordParameter h t≤ h := by
  obtain ⟨hl,hu⟩ := chordDensity_bounds hh ht
  have hp := (Real.exp_pos (-h)).trans_le hl
  exact ⟨by simpa only [Real.log_exp,chordParameter] using Real.log_le_log (Real.exp_pos _) hl,
    by simpa only [Real.log_exp,chordParameter] using Real.log_le_log hp hu⟩

@[simp] theorem chordParameter_zero (h : ℝ) : chordParameter h 0= -h := by simp [chordParameter,chordDensity]
@[simp] theorem chordParameter_one (h : ℝ) : chordParameter h 1=h := by simp [chordParameter,chordDensity]
theorem chordParameter_half (h : ℝ) : chordParameter h (1/2)=Real.log (Real.cosh h) := by
  unfold chordParameter chordDensity; rw [Real.cosh_eq]; congr 1; ring

theorem hasDerivAt_chordDensity (h t : ℝ) : HasDerivAt (chordDensity h) (Real.exp h-Real.exp (-h)) t := by
  change HasDerivAt (fun t : ℝ ↦ Real.exp (-h)+t*(Real.exp h-Real.exp (-h))) _ t
  simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (Real.exp h-Real.exp (-h))).const_add (Real.exp (-h))

theorem hasDerivAt_chordParameter {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (chordParameter h) (chordSpeed h t) t := by
  have hp := (Real.exp_pos (-h)).trans_le (chordDensity_bounds hh ht).1
  exact (hasDerivAt_chordDensity h t).log hp.ne'

theorem hasDerivAt_chordSpeed {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (chordSpeed h) (-(chordSpeed h t)^2) t := by
  have hp := (Real.exp_pos (-h)).trans_le (chordDensity_bounds hh ht).1
  have hd := (hasDerivAt_const t (Real.exp h-Real.exp (-h))).fun_div (hasDerivAt_chordDensity h t) hp.ne'
  change HasDerivAt (fun s ↦ (Real.exp h-Real.exp (-h))/chordDensity h s) _ t
  convert hd using 1 <;> first | rfl | (simp only [chordSpeed,zero_mul,zero_sub,div_pow]; ring)

theorem chordSpeed_bounds {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (0:ℝ) 1) :
    0≤ chordSpeed h t ∧ chordSpeed h t≤ Real.exp (2*h)-1 := by
  obtain ⟨hl,_⟩ := chordDensity_bounds hh ht
  have he := Real.exp_le_exp.mpr (show -h≤ h by linarith)
  have hp := (Real.exp_pos (-h)).trans_le hl
  refine ⟨div_nonneg (sub_nonneg.mpr he) hp.le,?_⟩
  change _/chordDensity h t≤_
  calc
    _ ≤ (Real.exp h-Real.exp (-h))/Real.exp (-h) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr he) (Real.exp_pos _) hl
    _ = Real.exp (2*h)-1 := by
      rw [show 2*h=h-(-h) by ring,Real.exp_sub]
      field_simp

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def pathApply : C(I,E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) := by
  let ev := fun (a : C(I,E →L[ℝ] F)) (h : C(I,E)) ↦
    (⟨fun i ↦ a i (h i),a.continuous.clm_apply h.continuous⟩ : C(I,F))
  let B := LinearMap.mk₂ ℝ ev (by intros; ext; rfl) (by intros; ext; rfl)
    (by intro a h k; ext i; exact (a i).map_add _ _) (by intro r a h; ext i; exact (a i).map_smul r _)
  refine LinearMap.mkContinuous₂ (E := C(I,E →L[ℝ] F)) (F := C(I,E)) (G := C(I,F))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) B 1 ?_
  intro a h
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro i
  change ‖a i (h i)‖ ≤ _
  rw [one_mul]
  exact ((a i).le_opNorm (h i)).trans (mul_le_mul (a.norm_coe_le_norm i) (h.norm_coe_le_norm i)
    (norm_nonneg (h i)) (norm_nonneg a))

theorem postcomp_hasFDerivAt {f : E → F} (hf : ContDiff ℝ 1 f) (g : C(I,E)) :
    HasFDerivAt (ContinuousMap.comp (⟨f,hf.continuous⟩ : C(E,F)))
      (pathApply ((⟨fderiv ℝ f,hf.continuous_fderiv (by decide)⟩ : C(E,E →L[ℝ] F)).comp g)) g := by
  let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hf.continuous_fderiv (by decide)⟩
  let A : C(I,E) → C(I,E →L[ℝ] F) := ContinuousMap.comp D
  have ha : Continuous A := ContinuousMap.continuous_postcomp D
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := (Metric.continuousAt_iff (f := A) (a := g)).mp ha.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(I,E)) hδ] with h hh
  have hh' : ‖h‖<δ := by simpa [Metric.mem_ball,dist_zero_right] using hh
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr
  intro i
  let q := fun s : ℝ ↦ g i+s • h i
  let R := fun s : ℝ ↦ f (q s)-s • (fderiv ℝ f (g i) (h i))
  let R' := fun s : ℝ ↦ (fderiv ℝ f (q s)-fderiv ℝ f (g i)) (h i)
  have hd (s : ℝ) : HasDerivAt R (R' s) s := by
    have hq : HasDerivAt q (h i) s := by simpa [q] using ((hasDerivAt_id s).smul_const (h i)).const_add (g i)
    have h₁ := ((hf.differentiable (by decide) (q s)).hasFDerivAt.comp_hasDerivAt s hq)
    have h₂ := (hasDerivAt_id s).smul_const (fderiv ℝ f (g i) (h i))
    simpa [R,R',Function.comp_def] using h₁.fun_sub h₂
  have hb (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ‖R' s‖≤ε*‖h‖ := by
    have hgs : dist (g+s • h) g<δ := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) hs.2.le).trans_lt hh'
    have hclose := hnear hgs
    have hpoint := (ContinuousMap.dist_apply_le_dist (f := A (g+s • h)) (g := A g) i).trans hclose.le
    change dist (fderiv ℝ f (q s)) (fderiv ℝ f (g i)) ≤ ε at hpoint
    have hnorm : ‖fderiv ℝ f (q s)-fderiv ℝ f (g i)‖≤ε := by
      rwa [dist_eq_norm (fderiv ℝ f (q s)) (fderiv ℝ f (g i))] at hpoint
    exact ((fderiv ℝ f (q s)-fderiv ℝ f (g i)).le_opNorm _).trans
      (mul_le_mul hnorm (h.norm_coe_le_norm i) (norm_nonneg _) hε.le)
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s _ ↦ (hd s).hasDerivWithinAt) hb
  change ‖f (g i+h i)-f (g i)-fderiv ℝ f (g i) (h i)‖≤ε*‖h‖
  simpa [R,q,sub_sub_sub_comm,sub_right_comm] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity

variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem postcomp_contDiff_nat (n : ℕ) (f : C(E,F)) (hf : ContDiff ℝ n (f : E → F)) :
    ContDiff ℝ n (f.comp : C(I,E) → C(I,F)) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (ContinuousMap.continuous_postcomp f)
  | succ n ih =>
    have hs : ContDiff ℝ ((n:ℕ∞ω)+1) (f : E → F) := hf
    obtain ⟨hfd,_,hDs⟩ := contDiff_succ_iff_fderiv.mp hs
    have h₁ : ContDiff ℝ 1 (f : E → F) := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ f,hDs.continuous⟩
    let A := fun g : C(I,E) ↦ pathApply (D.comp g)
    have he (g : C(I,E)) : HasFDerivAt f.comp (A g) g := postcomp_hasFDerivAt h₁ g
    have heq : fderiv ℝ (f.comp : C(I,E) → C(I,F))=A := funext (fun g ↦ (he g).fderiv)
    change ContDiff ℝ ((n:ℕ∞ω)+1) (f.comp : C(I,E) → C(I,F))
    apply (contDiff_succ_iff_fderiv (𝕜 := ℝ) (n := (n:ℕ∞ω)) (f := (f.comp : C(I,E) → C(I,F)))).mpr
    refine ⟨fun g ↦ (he g).differentiableAt,by simp,?_⟩
    rw [heq]
    exact (pathApply (I := I) (E := E) (F := F)).contDiff.comp (ih D hDs)

theorem postcomp_contDiff (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) :
    ContDiff ℝ ∞ (f.comp : C(I,E) → C(I,F)) :=
  contDiff_infty.mpr fun n ↦ postcomp_contDiff_nat n f (contDiff_infty.mp hf n)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [CompleteSpace E]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_smooth_representative {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) : ∃ g : E → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨b,hb,_,hs,_,hb₀⟩ := exists_contDiff_tsupport_subset (n := (⊤:ℕ∞)) (hW.mem_nhds hp)
  let k := fun x ↦ Real.smoothTransition (2*b x)
  have hk : ContDiff ℝ ∞ k := Real.smoothTransition.contDiff.comp (contDiff_const.mul hs)
  refine ⟨fun x ↦ k x • f x,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ W
    · exact hk.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds hx))
    · have hnb : x ∉ tsupport b := fun h ↦ hx (hb h)
      apply (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnb] with y hy
      simp [k,show b y=0 from hy,Real.smoothTransition.zero]
  · have htwo : Continuous (fun x ↦ (2:ℝ)*b x) := continuous_const.mul hs.continuous
    have hnear : ∀ᶠ x in 𝓝 p, 1<2*b x :=
      htwo.continuousAt (Ioi_mem_nhds (show 1<2*b p by rw [hb₀]; norm_num))
    filter_upwards [hnear] with x hx
    simp [k,Real.smoothTransition.one_of_one_le hx.le]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def affinePhaseMap : ((Space d) × (Space d)) →L[ℝ] (PhaseCurve d) := by
  let L : ((Space d) × (Space d)) →ₗ[ℝ] (PhaseCurve d) := {
    toFun := fun q ↦ affinePhase q.1 q.2
    map_add' := by
      intro a b
      ext t : 1
      apply Prod.ext <;> simp [affinePhase] <;> module
    map_smul' := by
      intro r a
      ext t : 1
      apply Prod.ext <;> simp [affinePhase,smul_sub,smul_add,smul_comm r] }
  exact LinearMap.toContinuousLinearMap L

@[simp] theorem affinePhaseMap_apply (q : ((Space d) × (Space d))) : affinePhaseMap q=affinePhase q.1 q.2 := rfl

@[simp] theorem affinePhase_diagonal (p : (Space d)) : affinePhase p p=ContinuousMap.const UnitInterval (p,(0:(Space d))) := by
  ext t : 1; simp [affinePhase]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

namespace SmoothEndpointFamily
variable {C : Space d → Cubic d} {σ r : ℝ} {p : Space d} (F : SmoothEndpointFamily C σ p r)

end SmoothEndpointFamily

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem obstruction_smul_coeff (s : ℝ) (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (w : (Space d)) :
    obstruction (s • c) J w=s • obstruction c J w := by
  simp only [obstruction,K_smul_coeff,map_smul,K_smul_right]
  module

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def horner : List V → ℝ → V
  | [], _ => 0
  | a :: p, t => a+t • horner p t

theorem continuous_horner (p : List V) : Continuous (horner p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih => exact continuous_const.add (continuous_id.smul ih)

theorem horner_coefficients_zero (p : List V) {δ M : ℝ} (hδ : 0 < δ)
    (hb : ∀ t : ℝ, 0< t → t<δ → ‖horner p t‖ ≤ M*t^p.length) :
    ∀ a ∈ p, a=0 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0< t := self_mem_nhdsWithin
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t<δ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
    have hnorm : Tendsto (fun x : ℝ ↦ ‖horner (a::p) x‖) (𝓝[>] 0) (𝓝 ‖horner (a::p) 0‖) :=
      (continuous_horner (a::p)).norm.continuousAt.continuousWithinAt
    have hlim : Tendsto (fun t : ℝ ↦ M*t^(a::p).length) (𝓝[>] 0) (𝓝 (M*(0:ℝ)^(a::p).length)) :=
      (continuous_const.mul (continuous_id.pow _)).continuousAt.continuousWithinAt
    have hle := le_of_tendsto_of_tendsto hnorm hlim
      ((hpos.and hsmall).mono fun t ht ↦ hb t ht.1 ht.2)
    have ha : a=0 := by simpa [horner] using hle
    have htail (t : ℝ) (ht : 0< t) (htδ : t<δ) : ‖horner p t‖ ≤ M*t^p.length := by
      have h := hb t ht htδ
      simp only [horner, ha, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        List.length_cons, pow_succ] at h
      apply le_of_mul_le_mul_right (a := t) _ ht
      linarith only [h]
    intro b hb'
    rcases List.mem_cons.mp hb' with rfl | hm
    · exact ha
    · exact ih htail b hm

end EuclideanMidpointRigidity
end
end

section

open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Jet

variable {d : ℕ}

end EuclideanMidpointRigidity

end

section

noncomputable section
open scoped ContDiff
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def firstProduct (C : (Space d) → (Cubic d)) (x l u v : (Space d)) : (Space d) := K (fderiv ℝ C x l) u v

def secondProduct (C : (Space d) → (Cubic d)) (x l m u v : (Space d)) : (Space d) :=
  K (fderiv ℝ (fderiv ℝ C) x l m) u v

theorem hasDerivAt_firstProduct (C : (Space d) → (Cubic d)) {t : ℝ} {x l u v : ℝ → (Space d)}
    {x' l' u' v' : (Space d)} (hc : ContDiffAt ℝ ∞ C (x t)) (hx : HasDerivAt x x' t)
    (hl : HasDerivAt l l' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ firstProduct C (x s) (l s) (u s) (v s))
      (secondProduct C (x t) x' (l t) (u t) (v t) + firstProduct C (x t) l' (u t) (v t) +
       firstProduct C (x t) (l t) u' (v t) + firstProduct C (x t) (l t) (u t) v') t := by
  have hJ : ContDiffAt ℝ 1 (fderiv ℝ C) (x t) := hc.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have hj := (hJ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hx
  simpa only [firstProduct,secondProduct,Function.comp_apply,K_add_coeff] using
    hasDerivAt_K (hj.clm_apply hl) hu hv

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem first_quartic_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let U := R e
    (2:ℝ) • K c z U + (2:ℝ) • B (R z) + (4:ℝ) • B (Z z) +
      (10:ℝ) • R (B z) + (6*a) • Z z - (4*a) • R z - (8:ℝ) • Z (B z) = 0 := by
  let y := fun t : ℝ ↦ e+t • z
  have hy : HasDerivAt y z 0 := by simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const z).const_add e
  have h₀ : y 0=e := by simp [y]
  have hj := J.hasFDerivAt.comp_hasDerivAt 0 hy
  have hq := hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hy
  have hu := hasDerivAt_K hj hy hy
  have ht₁ := (hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hu).fun_const_smul (2:ℝ)
  have ht₂ := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hq) hy hy).fun_const_smul (5:ℝ)
  have ht₃ := (hasDerivAt_K hj hy hq).fun_const_smul (4:ℝ)
  have hd := (ht₁.fun_add ht₂).fun_sub ht₃
  have hz : HasDerivAt (fun t ↦ obstruction c J (y t)) 0 0 := by
    simpa only [hE] using hasDerivAt_const (0:ℝ) (0:(Space d))
  have hh := hd.unique (by simpa [obstruction,← Nat.cast_smul_eq_nsmul ℝ] using hz)
  have hzero (u v : (Space d)) : K (0:(Cubic d)) u v=0 := rfl
  simp only [Function.comp_apply,h₀,he,hzero,zero_add,map_add,map_smul,K_add_coeff,K_add_right,
    K_smul_coeff,K_smul_right,K_symm _ z e] at hh
  dsimp only
  linear_combination (norm := module) hh

private theorem second_quartic_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let k := K c z z
    (2:ℝ) • K c z (R z+(2:ℝ) • Z z) +
      (2:ℝ) • B (K (J e) z z + (2:ℝ) • K (J z) e z) +
      (5:ℝ) • R k + (20:ℝ) • K (J (B z)) e z + (5*a) • K (J e) z z -
      (4*a) • K (J z) e z - (8:ℝ) • K (J z) e (B z) -
      (8:ℝ) • K (J e) z (B z) - (4:ℝ) • Z k = 0 := by
  have h₁ := hE (e+z)
  have h₂ := hE (e-z)
  have h₃ := hE e
  have h₄ := hE z
  dsimp only
  simp only [obstruction,sub_eq_add_neg,map_add,map_neg,map_smul,K_add_coeff,K_add_left,
    K_add_right,K_neg_coeff,K_neg_left,K_neg_right,K_smul_coeff,K_smul_right,
    K_symm _ z e,he,← Nat.cast_smul_eq_nsmul ℝ] at h₁ h₂ h₃ h₄ ⊢
  push_cast at h₁ h₂ h₃ h₄
  linear_combination (norm := module) (1/2:ℝ) • h₁ + (1/2:ℝ) • h₂ - h₃ - h₄

private theorem inner_axis_pair (c : (Cubic d)) (e x y : (Space d)) :
    ⟪K c x y,e⟫_ℝ =⟪K c e x,y⟫_ℝ := by
  rw [K_selfAdjoint,K_symm c x e,real_inner_comm]

theorem second_quartic_normal_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e : (Space d)} {a : ℝ}
    (he : K c e e=a • e) (hE : ∀ h, obstruction c J h=0) (z : (Space d)) :
    let B := K c e
    let R := fun l ↦ K (J l) e e
    let Z := K (J e) e
    let U := R e
    let k := K c z z
    20*⟪R (B z),z⟫_ℝ -6*⟪B z,R z⟫_ℝ +(7*a)*⟪Z z,z⟫_ℝ -
      4*⟪Z z,B z⟫_ℝ +5*⟪R k,e⟫_ℝ -4*⟪U,k⟫_ℝ =0 := by
  have h := congrArg (fun w : (Space d) ↦ ⟪w,e⟫_ℝ) (second_quartic_test he hE z)
  dsimp only at h ⊢
  simp only [inner_add_left,inner_sub_left,inner_zero_left,real_inner_smul_left,
    inner_axis_pair _ e,he,inner_add_right,real_inner_smul_right,real_inner_smul_left] at h
  rw [show ⟪e,K (J e) z z⟫_ℝ =⟪K (J e) z z,e⟫_ℝ from real_inner_comm _ _,
    show ⟪e,K (J z) e z⟫_ℝ =⟪K (J z) e z,e⟫_ℝ from real_inner_comm _ _] at h
  simp only [inner_axis_pair _ e] at h
  rw [show ⟪K c e z,K (J e) e z⟫_ℝ =⟪K (J e) e z,K c e z⟫_ℝ from real_inner_comm _ _,
    show ⟪K (J z) e e,K c e z⟫_ℝ =⟪K c e z,K (J z) e e⟫_ℝ from real_inner_comm _ _] at h
  linear_combination (norm := ring_nf) h

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem eigenpair_vector_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e x y : (Space d)} {a b s : ℝ}
    (hc : K c e e=a • e) (hE : ∀ l, obstruction c J l=0)
    (hx : K c e x=b • x) (hy : K c e y=s • y) :
    let U := K (J e) e e
    (2*s+10*b-4*a)*⟪K (J x) e e,y⟫_ℝ +(4*s+6*a-8*b)*⟪K (J e) e x,y⟫_ℝ +
      2*⟪U,K c x y⟫_ℝ =0 := by
  have h := congrArg (fun w : (Space d) ↦ ⟪w,y⟫_ℝ) (first_quartic_test hc hE x)
  dsimp only at h ⊢
  simp only [inner_add_left,inner_sub_left,inner_zero_left,real_inner_smul_left,hx,map_smul,
    K_smul_coeff,K_smul_right,K_selfAdjoint c e _ y,hy,real_inner_smul_right,
    K_selfAdjoint c x _ y] at h
  linarith only [h]

theorem eigenpair_normal_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {e g x y : (Space d)} {a b s : ℝ}
    (hc : K c e e=a • e) (hE : ∀ l, obstruction c J l=0)
    (hg : ∀ l, ⟪K (J l) e e,e⟫_ℝ =⟪g,l⟫_ℝ)
    (hx : K c e x=b • x) (hy : K c e y=s • y) :
    let U := K (J e) e e
    (20*b-6*s)*⟪K (J x) e e,y⟫_ℝ + (20*s-6*b)*⟪K (J y) e e,x⟫_ℝ +
      (14*a-4*(b+s))*⟪K (J e) e x,y⟫_ℝ + 10*⟪g,K c x y⟫_ℝ - 8*⟪U,K c x y⟫_ℝ =0 := by
  have h := second_quartic_normal_test hc hE (x+y)
  have h₁ := second_quartic_normal_test hc hE x
  have h₂ := second_quartic_normal_test hc hE y
  dsimp only at h h₁ h₂ ⊢
  have hz : ⟪K (J e) e y,x⟫_ℝ =⟪K (J e) e x,y⟫_ℝ := by
    rw [K_selfAdjoint,real_inner_comm]
  simp only [K_add_left,K_add_right,map_add,K_add_coeff,inner_add_left,inner_add_right,
    K_symm c y x,hx,hy,map_smul,K_smul_coeff,real_inner_smul_left,real_inner_smul_right,hg,hz,
    show ⟪x,K (J y) e e⟫_ℝ =⟪K (J y) e e,x⟫_ℝ from real_inner_comm _ _,
    show ⟪y,K (J x) e e⟫_ℝ =⟪K (J x) e e,y⟫_ℝ from real_inner_comm _ _] at h h₁ h₂
  linear_combination h-h₁-h₂

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

namespace LiftedSection
variable (S : LiftedSection d)

def cubic (p : (Space d)) := (S.a p)⁻¹ • S.field p
theorem normalized_eigenvector {p : (Space d)} (hp : p ∈ S.domain) {f : (Space d)} {s : ℝ}
    (hf : K (S.field p) (S.axis p) f=(s*S.a p) • f) :
    K (S.cubic p) (S.axis p) f=s • f := by
  simp only [cubic,K_smul_coeff,hf,smul_smul]
  rw [mul_left_comm,inv_mul_cancel₀ (show S.a p≠0 from (S.positive p hp).ne'),mul_one]

theorem normalized_axis {p : (Space d)} (hp : p ∈ S.domain) :
    K (S.cubic p) (S.axis p) (S.axis p)=(1:ℝ) • S.axis p :=
  S.normalized_eigenvector hp (by simpa only [a,one_mul] using S.critical p hp)

end LiftedSection
end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Submodule
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity

theorem extend_orthonormal_eigenvectors {d : ℕ} {ι : Type*} [Fintype ι]
    (T : Space d →ₗ[ℝ] Space d) (hT : T.IsSymmetric) (f : ι → Space d) (a : ι → ℝ)
    (hf : Orthonormal ℝ f) (he : ∀ i, T (f i)=a i • f i) :
    ∃ (n : ℕ) (B : OrthonormalBasis (ι ⊕ Fin n) ℝ (Space d)) (s : Fin n → ℝ),
      (∀ i, B (.inl i)=f i) ∧ ∀ i, T (B (.inr i))=s i • B (.inr i) := by
  classical
  let P := span ℝ (range f)
  have hP : ∀ z ∈ P, T z ∈ P := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [he]
      exact P.smul_mem _ (subset_span (mem_range_self i))
    | zero => simp
    | add x y _ _ hx hy => simpa using P.add_mem hx hy
    | smul r x _ hx => simpa using P.smul_mem r hx
  have hi : ∀ z ∈ Pᗮ, T z ∈ Pᗮ := by
    intro z hz
    apply (P.mem_orthogonal _).2
    intro w hw
    rw [← hT w z]
    exact P.inner_right_of_mem_orthogonal (hP w hw) hz
  let n := Module.finrank ℝ Pᗮ
  let H := hT.restrict_invariant hi
  let V : OrthonormalBasis (Fin n) ℝ Pᗮ := H.eigenvectorBasis rfl
  let s : Fin n → ℝ := H.eigenvalues rfl
  let F : ι ⊕ Fin n → Space d := Sum.elim f (fun i ↦ (V i : Space d))
  have horth (i : ι) (j : Fin n) : ⟪f i,(V j : Space d)⟫_ℝ =0 :=
    P.inner_right_of_mem_orthogonal (subset_span (mem_range_self i)) (V j).property
  have hon : Orthonormal ℝ F := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simpa [F] using orthonormal_iff_ite.mp hf i j
      | inr j => simpa [F] using horth i j
    | inr i =>
      cases j with
      | inl j => simpa [F] using (inner_eq_zero_symm.mp (horth j i))
      | inr j =>
        have h := orthonormal_iff_ite.mp V.orthonormal i j
        simpa [F,Submodule.coe_inner] using h
  let Q := span ℝ (range F)
  have hpq : P≤ Q := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact subset_span (mem_range_self (f := F) (Sum.inl i)))
  have hq : Pᗮ≤ Q := by
    intro w hw
    let z : Pᗮ := ⟨w,hw⟩
    have h := congrArg (fun w : Pᗮ ↦ (w : Space d)) (V.sum_repr z)
    change (∑ i, V.repr z i • V i : Pᗮ).val=w at h
    rw [Submodule.coe_sum] at h
    rw [← h]
    exact Q.sum_mem fun i _ ↦ Q.smul_mem _ (subset_span (mem_range_self (f := F) (Sum.inr i)))
  have htop : ⊤≤ Q := by rw [← P.isCompl_orthogonal.sup_eq_top]; exact sup_le hpq hq
  let B := OrthonormalBasis.mk hon htop
  have hB : ⇑B=F := OrthonormalBasis.coe_mk _ _
  refine ⟨n,B,s,fun i ↦ congrFun hB (.inl i),?_⟩
  intro i
  rw [congrFun hB (.inr i)]
  exact congrArg (fun w : Pᗮ ↦ (w : Space d)) (H.apply_eigenvectorBasis (n := n) rfl i)

end EuclideanMidpointRigidity
end
end

section

open Set Filter
open scoped InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem cycle_slots (c : (Cubic d)) (e v : (Space d)) :
    ⟪K c v v,e⟫_ℝ = ⟪K c e v,v⟫_ℝ := by
  rw [K_selfAdjoint, K_symm c v e, real_inner_comm]

private theorem cubic_even_part (c : (Cubic d)) (e v : (Space d)) (s t : ℝ) :
    let P := fun x : (Space d) ↦ ⟪K c x x,x⟫_ℝ
    P (s • e + t • v) + P (s • e + (-t) • v) =
      2*s^3*P e + 6*s*t^2*⟪K c e v,v⟫_ℝ := by
  dsimp only
  simp only [K_add_left, K_add_right, K_smul_left, K_smul_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    K_symm c v e, cycle_slots c e v]
  ring

theorem maximizing_axis_spectral_bounds {c : (Cubic d)} {a : ℝ} (ha : 0 ≤ a)
    (diag : ∀ u : (Space d), ‖u‖=1 → ⟪K c u u,u⟫_ℝ ≤ a) {e v : (Space d)}
    (he : ‖e‖=1) (hv : ‖v‖=1) (hort : ⟪e,v⟫_ℝ =0) (hmax : ⟪K c e e,e⟫_ℝ =a) :
    -a ≤ ⟪K c e v,v⟫_ℝ ∧ ⟪K c e v,v⟫_ℝ ≤ a/2 := by
  let b := ⟪K c e v,v⟫_ℝ
  have hnorm (z : (Space d)) := cubic_diagonal_norm_bound c a ha diag z
  have hlow := real_inner_le_norm (-K c v v) e
  rw [inner_neg_left, norm_neg, he, mul_one, cycle_slots] at hlow
  have hnv : ‖K c v v‖ ≤ a := by simpa [hv] using hnorm v
  refine ⟨by linarith,?_⟩
  let y := fun t : ℝ ↦ (1-t^2) • e + (2*t) • v
  have hlen (t : ℝ) : ‖y t‖ = 1+t^2 := by
    have h := norm_add_sq_real ((1-t^2) • e) ((2*t) • v)
    simp only [real_inner_smul_left, real_inner_smul_right, hort, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, he, hv, mul_one, sq_abs] at h
    change ‖(1-t^2) • e+(2*t) • v‖ = 1+t^2
    nlinarith [norm_nonneg (y t), sq_nonneg t, sq_nonneg (t^2)]
  have hside (t : ℝ) : ⟪K c (y t) (y t),y t⟫_ℝ ≤ a*(1+t^2)^3 := by
    calc
      _ ≤ ‖K c (y t) (y t)‖ * ‖y t‖ := real_inner_le_norm _ _
      _ ≤ (a * ‖y t‖^2) * ‖y t‖ := mul_le_mul_of_nonneg_right (hnorm _) (norm_nonneg _)
      _ = _ := by rw [hlen]; ring
  have heven (t : ℝ) : (1-t^2)^3*a + 12*(1-t^2)*t^2*b ≤ a*(1+t^2)^3 := by
    have h := cubic_even_part c e v (1-t^2) (2*t)
    dsimp only at h
    rw [hmax] at h
    have h₂ := hside (-t)
    simp only [y, neg_sq, mul_neg] at h₂
    have h₁ := hside t
    dsimp [y] at h₁
    dsimp [b]
    linarith only [h,h₁,h₂]
  have hdiv (t : ℝ) (ht : 0< t) : 12*(1-t^2)*b ≤ a*(6+2*t^4) := by
    apply le_of_mul_le_mul_right (a := t^2) _ (sq_pos_of_pos ht)
    linarith only [heven t]
  have h₁ : Tendsto (fun t : ℝ ↦ 12*(1-t^2)*b) (𝓝[>] 0) (𝓝 (12*(1-(0:ℝ)^2)*b)) :=
    (show ContinuousAt (fun t : ℝ ↦ 12*(1-t^2)*b) 0 by fun_prop).continuousWithinAt
  have h₂ : Tendsto (fun t : ℝ ↦ a*(6+2*t^4)) (𝓝[>] 0) (𝓝 (a*(6+2*(0:ℝ)^4))) :=
    (show ContinuousAt (fun t : ℝ ↦ a*(6+2*t^4)) 0 by fun_prop).continuousWithinAt
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hb := le_of_tendsto_of_tendsto h₁ h₂ (hpos.mono fun t ht ↦ hdiv t ht)
  change b ≤ a/2
  linarith only [hb]

end EuclideanMidpointRigidity
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic

variable {d : ℕ}

def term (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (out i j k l : (Space d)) : ℝ :=
  2*⟪K c i (K (J j) k l),out⟫_ℝ +5*⟪K (J (K c i j)) k l,out⟫_ℝ -
    4*⟪K (J i) j (K c k l),out⟫_ℝ

private theorem term_diagonal (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (out z : (Space d)) :
    term c J out z z z z=⟪obstruction c J z,out⟫_ℝ := by
  simp only [term,obstruction,inner_sub_left,inner_add_left,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left]
  norm_num

private theorem term_add₁ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o a b j k l : (Space d)) :
    term c J o (a+b) j k l=term c J o a j k l+term c J o b j k l := by
  simp only [term,K_add_left,map_add,K_add_coeff,inner_add_left]; ring

private theorem term_add₂ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i a b k l : (Space d)) :
    term c J o i (a+b) k l=term c J o i a k l+term c J o i b k l := by
  simp only [term,K_add_right,K_add_left,map_add,K_add_coeff,inner_add_left]; ring

private theorem term_add₃ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j a b l : (Space d)) :
    term c J o i j (a+b) l=term c J o i j a l+term c J o i j b l := by
  simp only [term,K_add_right,K_add_left,inner_add_left]; ring

private theorem term_add₄ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k a b : (Space d)) :
    term c J o i j k (a+b)=term c J o i j k a+term c J o i j k b := by
  simp only [term,K_add_right,inner_add_left]; ring

private theorem term_neg₁ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o (-i) j k l= -term c J o i j k l := by
  simp only [term,K_neg_left,map_neg,K_neg_coeff,inner_neg_left]; ring

private theorem term_neg₂ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i (-j) k l= -term c J o i j k l := by
  simp only [term,K_neg_left,K_neg_right,map_neg,K_neg_coeff,inner_neg_left]; ring

private theorem term_neg₃ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j (-k) l= -term c J o i j k l := by
  simp only [term,K_neg_left,K_neg_right,inner_neg_left]; ring

private theorem term_neg₄ (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (o i j k l : (Space d)) :
    term c J o i j k (-l)= -term c J o i j k l := by
  simp only [term,K_neg_right,inner_neg_left]; ring

def row22 {V : Type*} (F : V → V → V → V → ℝ) (a b : V) :=
  F a a b b+F a b a b+F a b b a+F b a a b+F b a b a+F b b a a

def row211 {V : Type*} (F : V → V → V → V → ℝ) (a b c : V) :=
  F a a b c+F a a c b+F a b a c+F a c a b+F a b c a+F a c b a+
  F b a a c+F c a a b+F b a c a+F c a b a+F b c a a+F c b a a

theorem row22_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b : (Space d)) :
    row22 (term c J o) a b=0 := by
  have h (w : (Space d)) : term c J o w w w w=0 := by rw [term_diagonal,hE,inner_zero_left]
  have h₁ := h (a+b)
  have h₂ := h (a+(-b))
  simp only [term_add₁,term_add₂,term_add₃,term_add₄,term_neg₁,term_neg₂,term_neg₃,term_neg₄] at h₁ h₂
  dsimp only [row22]
  linear_combination h₁/2+h₂/2-h a-h b

theorem row211_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b w : (Space d)) :
    row211 (term c J o) a b w=0 := by
  have h₁ := row22_zero hE o a (b+w)
  have h₂ := row22_zero hE o a b
  have h₃ := row22_zero hE o a w
  simp only [row22,term_add₁,term_add₂,term_add₃,term_add₄] at h₁ h₂ h₃
  dsimp only [row211]
  linear_combination h₁-h₂-h₃

def cubicEntry (c : (Cubic d)) (i j k : (Space d)) := ⟪K c i j,k⟫_ℝ
def jetEntry (J : (Space d) →L[ℝ] (Cubic d)) (i j k l : (Space d)) := cubicEntry (J i) j k l

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

theorem cubicEntry_swap₁ (c : (Cubic d)) (i j k : (Space d)) : cubicEntry c i j k=cubicEntry c j i k := by
  simp only [cubicEntry,K_symm c i j]

theorem cubicEntry_swap₂ (c : (Cubic d)) (i j k : (Space d)) : cubicEntry c i j k=cubicEntry c i k j := by
  simp only [cubicEntry,K_selfAdjoint c i j k]
  exact real_inner_comm _ _

theorem jetEntry_swap₁ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l j i k :=
  cubicEntry_swap₁ _ _ _ _

theorem jetEntry_swap₂ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l i k j :=
  cubicEntry_swap₂ _ _ _ _

end EuclideanMidpointRigidity.Quartic
end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

theorem gradient_zero [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hmax : ∀ᶠ q in 𝓝 p, S.Maximizes q) : gradient S.a p=0 := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (S.isOpen.mem_nhds hp)
  obtain ⟨a, hc⟩ := ScalarJetAmplitude.constant d (Metric.ball p r) S.field
    Metric.isOpen_ball (convex_ball _ _).isPreconnected (S.smooth.mono sub) (S.equations.mono sub)
  have agree : S.a =ᶠ[𝓝 p] fun _ ↦ a := by
    filter_upwards [Metric.ball_mem_nhds p hr, hmax] with q hq hqmax
    have h := amplitude_eq_of_unit_max (S.unit q (sub hq)) (S.positive q (sub hq)).le hqmax rfl
    exact h.symm.trans (hc q hq)
  exact agree.gradient_eq.trans (gradient_fun_const p a)

theorem amplitude_constant [ScalarJetAmplitude] (hconn : IsPreconnected S.domain) (hmax : ∀ p ∈ S.domain, S.Maximizes p) :
    ∃ a : ℝ, ∀ p ∈ S.domain, S.a p=a := by
  apply S.isOpen.exists_is_const_of_fderiv_eq_zero hconn ((contDiffOn_sectionValue S.smooth S.smoothAxis).differentiableOn (by simp))
  intro p hp
  have hm := (show ∀ᶠ q in 𝓝 p, q ∈ S.domain from S.isOpen.mem_nhds hp).mono hmax
  have h := S.gradient_zero hp hm
  change fderiv ℝ S.a p=0
  rw [← toDual_gradient (f := S.a),h,map_zero]

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def displacementLine (p l : (Space d)) (t : ℝ) := p+t • l

@[simp] theorem displacementLine_zero (p l : (Space d)) : displacementLine p l 0=p := by simp [displacementLine]

theorem hasDerivAt_displacementLine (p l : (Space d)) : HasDerivAt (displacementLine p l) l 0 := by
  change HasDerivAt (fun t : ℝ ↦ p+t • l) l 0
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p

theorem differentiableAlongLine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Space d) → F} {p : (Space d)} (hf : DifferentiableAt ℝ f p) (l : (Space d)) :
    HasDerivAt (f ∘ displacementLine p l) (fderiv ℝ f p l) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_displacementLine p l) (displacementLine_zero p l).symm

namespace LiftedSection
variable (S : LiftedSection d)

theorem stationary_value [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    fderiv ℝ S.a p=0 := by
  rw [← toDual_gradient (f := S.a), S.gradient_zero hp ((show ∀ᶠ q in 𝓝 p, q ∈ S.domain from S.isOpen.mem_nhds hp).mono hm), map_zero]

theorem stationary_axial_component [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    ⟪K (fderiv ℝ S.field p l) (S.axis p) (S.axis p),S.axis p⟫_ℝ =0 := by
  rw [← sectionValue_gradient S.isOpen S.smooth S.smoothAxis S.unit hp (S.critical _ hp),inner_gradient_left]
  exact congrArg (fun f : (Space d) →L[ℝ] ℝ ↦ f l) (S.stationary_value hp hm)

theorem stationary_axial_source [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    K (fderiv ℝ S.field p (S.axis p)) (S.axis p) (S.axis p)=0 := by
  let U := K (fderiv ℝ S.field p (S.axis p)) (S.axis p) (S.axis p)
  have h := critical_axis_source (S.positive p hp).ne' (S.critical _ hp) (S.equations.quartic hp)
  change 7*⟪K (fderiv ℝ S.field p U) (S.axis p) (S.axis p),S.axis p⟫_ℝ =13*⟪U,U⟫_ℝ at h
  rw [S.stationary_axial_component hp hm U] at h
  exact inner_self_eq_zero.mp (show ⟪U,U⟫_ℝ =0 by linarith)

theorem straight_axis [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    fderiv ℝ S.axis p (S.axis p)=0 := by
  rw [S.lift p hp,liftStep,S.stationary_axial_source hp hm,smul_zero]

theorem axis_derivative_transverse {p : (Space d)} (hp : p ∈ S.domain) (l : (Space d)) :
    ⟪fderiv ℝ S.axis p l,S.axis p⟫_ℝ =0 := by
  let line := displacementLine p l
  have h₀ : line 0=p := displacementLine_zero p l
  have hn₀ : S.domain ∈ 𝓝 (line 0) := by rw [h₀]; exact S.isOpen.mem_nhds hp
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ S.domain := (hasDerivAt_displacementLine p l).continuousAt hn₀
  have he := differentiableAlongLine ((S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)) l
  have hz : HasDerivAt (fun t ↦ ⟪S.axis (line t),S.axis (line t)⟫_ℝ) 0 0 :=
    (hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq <| hn.mono fun t ht ↦ by
      change ⟪S.axis (line t),S.axis (line t)⟫_ℝ =1
      rw [real_inner_self_eq_norm_sq,S.unit (line t) ht,one_pow]
  have h := (he.inner ℝ he).unique hz
  simp only [Function.comp_apply,displacementLine_zero,real_inner_comm (S.axis p)] at h
  rw [real_inner_comm]
  linarith only [h]

theorem axis_riccati [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    fderiv ℝ (fderiv ℝ S.axis) p (S.axis p) l = -fderiv ℝ S.axis p (fderiv ℝ S.axis p l) := by
  let line := displacementLine p l
  have h₀ : line 0=p := displacementLine_zero p l
  have hn₀ : S.domain ∈ 𝓝 (line 0) := by rw [h₀]; exact S.isOpen.mem_nhds hp
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ S.domain := (hasDerivAt_displacementLine p l).continuousAt hn₀
  have he := S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)
  have hA : ContDiffAt ℝ 1 (fderiv ℝ S.axis) p := he.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have dA := differentiableAlongLine (hA.differentiableAt (by norm_num)) l
  have de := differentiableAlongLine (he.differentiableAt (by simp)) l
  have hz : HasDerivAt (fun t ↦ fderiv ℝ S.axis (line t) (S.axis (line t))) 0 0 :=
    (hasDerivAt_const 0 (0:(Space d))).congr_of_eventuallyEq <| hn.mono fun _ ht ↦ S.straight_axis ht hm
  have h := (dA.clm_apply de).unique hz
  simp only [Function.comp_apply,displacementLine_zero] at h
  rw [(he.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) (S.axis p) l]
  linear_combination (norm := module) h

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

def traceWeight (b : ℝ) := b*(1/2-b)

structure LowPair (b c x y z : ℝ) : Prop where
  normal : (20*c-6*b)*x+(20*b-6*c)*y+(14-4*b-4*c)*z=0
  first : (b+5*c-2)*x+(2*b-4*c+3)*z=0
  second : (5*b+c-2)*y+(-4*b+2*c+3)*z=0

def weightedPairNumerator (b c x y z : ℝ) :=
  (1/2-b-c)*z*((1-2*c)*x+(1-2*b)*y)-(traceWeight b+traceWeight c)*x*y

private theorem weighted_ratio (u v s t z : ℝ) (hD : 50-18*u≠0) (hH : 14-4*u-u^2≠0)
    (hM : 57*u-28≠0) (hZ : (50-18*u)*z=(26-25*u)*s)
    (hS : (50-18*u)*v*t=2*(14-4*u-u^2)*s) (hV : (57*u-28)*v^2=(14-4*u-u^2)*(3*u-2)) :
    (1/2-u)*z*((1-u)*s+v*t)-(u-u^2-v^2)/8*(s^2-t^2) =
      t^2*(3*(3-2*u)*(7-10*u)*(26-25*u)*(84-334*u+415*u^2-102*u^3)/
        (8*(57*u-28)^2*(14-4*u-u^2))) := by
  let D := 50-18*u
  let H := 14-4*u-u^2
  let M := 57*u-28
  let K := 26-25*u
  let Q := fun w : ℝ ↦ w*(1/2-u)*K/(2*H)*((1-u)*D/(2*H)+1) -
    (u-u^2-w)/8*(D^2*w/(4*H^2)-1)
  change D≠0 at hD
  change H≠0 at hH
  change M≠0 at hM
  have hz : z=K*s/D := (eq_div_iff hD).mpr (by simpa [D,K,mul_comm z] using hZ)
  have hs : s=D*v*t/(2*H) := (eq_div_iff (mul_ne_zero (by norm_num) hH)).mpr
    (by simpa only [H,D,mul_comm s] using hS.symm)
  have hv : v^2=H*(3*u-2)/M := (eq_div_iff hM).mpr (by simpa only [M,H,mul_comm (v^2)] using hV)
  calc
    _ = t^2*Q (v^2) := by rw [hz,hs]; dsimp only [Q]; field_simp; ring
    _ = _ := by
      rw [hv]
      change t^2*Q (H*(3*u-2)/M)=t^2*(3*(3-2*u)*(7-10*u)*K*
        (84-334*u+415*u^2-102*u^3)/(8*M^2*H))
      dsimp only [Q]
      field_simp [hH,hM]
      dsimp only [K,D,H,M]
      ring

theorem LowPair.weighted_pos {b c x y z : ℝ} (L : LowPair b c x y z)
    (hb : -1≤ b) (hc : -1≤ c) (hb' : b<1/2) (hc' : c<1/2) (hne : ¬(x=0 ∧ y=0 ∧ z=0)) :
    0< weightedPairNumerator b c x y z := by
  let u := b+c
  let v := b-c
  let s := x+y
  let t := x-y
  have hu₀ : -2≤ u := by dsimp [u]; linarith
  have hu₁ : u<1 := by dsimp [u]; linarith
  have hD : 0<50-18*u := by linarith
  have hH : 0<14-4*u-u^2 := by nlinarith only [mul_nonneg (by linarith : 0≤ u+5) (by linarith : 0≤1-u)]
  have r₁ : 7*u*s-13*v*t+(14-4*u)*z=0 := by dsimp [u,v,s,t]; linear_combination L.normal
  have r₂ : (3*u-2)*s-2*v*t+(6-2*u)*z=0 := by dsimp [u,v,s,t]; linear_combination L.first+L.second
  have r₃ : (3*u-2)*t-2*v*s+6*v*z=0 := by dsimp [u,v,s,t]; linear_combination L.first-L.second
  let D := 50-18*u
  let H := 14-4*u-u^2
  let M := 57*u-28
  let K := 26-25*u
  have hZ : D*z=K*s := by dsimp only [D,K]; linear_combination 13*r₂-2*r₁
  have hS : D*v*t=2*H*s := by
    dsimp only [D,H,K] at *
    linear_combination -(50-18*u)/2*r₂+(3-u)*hZ
  have hT : D*(3*u-2)*t=2*v*M*s := by
    dsimp only [D,M,K] at *
    linear_combination (50-18*u)*r₃-6*v*hZ
  have ht : t≠0 := by
    intro ht
    have hs : s=0 := (mul_eq_zero.mp (show (2*H)*s=0 by rw [← hS,ht,mul_zero])).resolve_left (by positivity)
    have hz : z=0 := (mul_eq_zero.mp (show D*z=0 by rw [hZ,hs,mul_zero])).resolve_left hD.ne'
    apply hne
    dsimp only [s,t] at hs ht
    exact ⟨by linarith,by linarith,hz⟩
  have hV : M*v^2=H*(3*u-2) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (D*t)*(M*v^2-H*(3*u-2))=0 by linear_combination M*v*hS-H*hT)).resolve_left
    exact mul_ne_zero hD.ne' ht
  have hM : M≠0 := by
    intro h₀
    have hz := (mul_eq_zero.mp (show H*(3*u-2)=0 by rw [← hV,h₀,zero_mul])).resolve_left hH.ne'
    dsimp only [M] at h₀
    linarith
  have hstrict : v^2<(1-u)^2 := by
    dsimp only [v,u]
    nlinarith only [mul_pos (by linarith : 0<1-2*b) (by linarith : 0<1-2*c)]
  have hu : u<7/10 := by
    by_contra! hn
    have hgap : M*(v^2-(1-u)^2)=3*u*(3-2*u)*(10*u-7) := by
      dsimp only [M,H] at hV ⊢
      linear_combination hV
    have hn₁ : M*(v^2-(1-u)^2)<0 := mul_neg_of_pos_of_neg (by dsimp [M]; linarith) (sub_neg.mpr hstrict)
    have hn₂ : 0≤3*u*(3-2*u)*(10*u-7) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith only [hgap,hn₁,hn₂]
  have hpoly : 0<84-334*u+415*u^2-102*u^3 := by
    nlinarith only [mul_nonneg (by linarith : 0≤72-102*u) (sq_nonneg u),sq_nonneg (343*u-167)]
  have he : weightedPairNumerator b c x y z =
      (1/2-u)*z*((1-u)*s+v*t)-(u-u^2-v^2)/8*(s^2-t^2) := by
    dsimp [weightedPairNumerator,traceWeight,u,v,s,t]
    ring
  rw [he,weighted_ratio u v s t z hD.ne' hH.ne' hM hZ hS hV]
  have h₁ : 0<3-2*u := by linarith
  have h₂ : 0<7-10*u := by linarith
  have h₃ : 0<26-25*u := by linarith
  have h₄ : 0<(57*u-28)^2 := sq_pos_of_ne_zero hM
  positivity

theorem LowPair.diagonal {b x z : ℝ} (L : LowPair b b x x z) (hb : -1≤ b) (hb' : b≤1/2) :
    x=0 ∧ z=0 := by
  have h : (2*b^2+4*b-7)*x=0 := by
    linear_combination (14-8*b)/4*L.first-(3-2*b)/4*L.normal
  have hn : 2*b^2+4*b-7<0 := by
    nlinarith only [mul_nonneg (by linarith : 0≤ b+1) (by linarith : 0≤1/2-b),hb']
  have hx := (mul_eq_zero.mp h).resolve_left hn.ne
  have hz := L.first
  rw [hx,mul_zero,zero_add] at hz
  exact ⟨hx,(mul_eq_zero.mp hz).resolve_left (by linarith)⟩

theorem LowPair.upper {b x z : ℝ} (L : LowPair b (1/2) x 0 z) (hb : b≤1/2) :
    x=0 ∧ z=0 := by
  have h := L.second
  rw [mul_zero,zero_add] at h
  have hz := (mul_eq_zero.mp h).resolve_left (by linarith)
  have hn := L.normal
  rw [hz,mul_zero,mul_zero,add_zero,add_zero] at hn
  exact ⟨(mul_eq_zero.mp hn).resolve_left (by linarith),hz⟩

theorem LowPair.swap {b c x y z : ℝ} (L : LowPair b c x y z) : LowPair c b y x z where
  normal := by linear_combination L.normal
  first := by linear_combination L.second
  second := by linear_combination L.first

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def axisSlice (p : (Space d)) : (Space d) →L[ℝ] (Space d) := (S.cubic p).val (S.axis p)
def normalizedJet (p : (Space d)) : (Space d) →L[ℝ] Cubic d := (S.a p)⁻¹ • fderiv ℝ S.field p
def sliceRate (p : (Space d)) : (Space d) →L[ℝ] (Space d) := (S.normalizedJet p (S.axis p)).val (S.axis p)

theorem normalizedJet_obstruction {p : (Space d)} (hp : p ∈ S.domain) (w : (Space d)) :
    obstruction (S.cubic p) (S.normalizedJet p) w=0 := by
  rw [cubic,obstruction_smul_coeff]
  suffices obstruction (S.field p) (S.normalizedJet p) w=(S.a p)⁻¹ • obstruction (S.field p) (fderiv ℝ S.field p) w by
    rw [this,S.equations.quartic hp w,smul_zero,smul_zero]
  simp only [obstruction,normalizedJet,smul_apply,K_smul_coeff,K_smul_right]
  module

theorem normalizedJet_axial [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    K (S.normalizedJet p (S.axis p)) (S.axis p) (S.axis p)=0 := by
  simp only [normalizedJet,smul_apply,K_smul_coeff,S.stationary_axial_source hp hm,smul_zero]

theorem normalizedJet_axial_inner [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    ⟪K (S.normalizedJet p l) (S.axis p) (S.axis p),S.axis p⟫_ℝ =0 := by
  simp only [normalizedJet,smul_apply,K_smul_coeff,real_inner_smul_left,S.stationary_axial_component hp hm,mul_zero]

theorem normalized_critical_derivative [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    K (S.normalizedJet p l) (S.axis p) (S.axis p) =
      fderiv ℝ S.axis p l - (2:ℝ) • S.axisSlice p (fderiv ℝ S.axis p l) := by
  have ha : S.a p≠0 := (S.positive _ hp).ne'
  have h := critical_section_differential S.isOpen S.smooth S.smoothAxis S.critical hp l
  change S.a p • _ - (2:ℝ) • _ = _ - (fderiv ℝ S.a p l) • _ at h
  rw [S.stationary_value hp hm,zero_apply,zero_smul,sub_zero] at h
  change K (S.normalizedJet p l) _ _ = _ - (2:ℝ) • K (S.cubic p) _ _
  simp only [normalizedJet,smul_apply,K_smul_coeff,cubic,← h,smul_sub,smul_smul,inv_mul_cancel₀ ha,one_smul]
  rw [mul_comm (S.a p)⁻¹]

theorem normalized_entry_gap [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q)
    (l x : (Space d)) {b : ℝ} (hx : S.axisSlice p x=b • x) :
    ⟪K (S.normalizedJet p l) (S.axis p) (S.axis p),x⟫_ℝ =(1-2*b)*⟪x,fderiv ℝ S.axis p l⟫_ℝ := by
  rw [S.normalized_critical_derivative hp hm,inner_sub_left,real_inner_smul_left]
  change ⟪fderiv ℝ S.axis p l,x⟫_ℝ -2*⟪K (S.cubic p) (S.axis p) (fderiv ℝ S.axis p l),x⟫_ℝ =_
  change K (S.cubic p) (S.axis p) x=b • x at hx
  rw [K_selfAdjoint,hx,real_inner_smul_right,real_inner_comm x]
  ring

theorem ruling_low_pair [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q)
    (x y : (Space d)) {b c : ℝ} (hx : S.axisSlice p x=b • x) (hy : S.axisSlice p y=c • y) :
    LowPair b c ((1-2*b)*⟪x,fderiv ℝ S.axis p y⟫_ℝ) ((1-2*c)*⟪y,fderiv ℝ S.axis p x⟫_ℝ)
      ⟪x,S.sliceRate p y⟫_ℝ := by
  let J := S.normalizedJet p
  let e := S.axis p
  let D := S.cubic p
  have h₄ : ∀ l, obstruction D J l=0 := S.normalizedJet_obstruction hp
  have ha : K D e e=(1:ℝ) • e := S.normalized_axis hp
  have hg (l : (Space d)) : ⟪K (J l) e e,e⟫_ℝ =⟪(0:(Space d)),l⟫_ℝ := by
    rw [inner_zero_left]; exact S.normalizedJet_axial_inner hp hm l
  have hU : K (J e) e e=0 := S.normalizedJet_axial hp hm
  have he₁ : K D e x=b • x := hx
  have he₂ : K D e y=c • y := hy
  have r₁ := eigenpair_vector_row ha h₄ he₂ he₁
  have r₂ := eigenpair_vector_row ha h₄ he₁ he₂
  have r₃ := eigenpair_normal_row ha h₄ hg he₂ he₁
  have hz₁ : ⟪K (J e) e x,y⟫_ℝ =⟪x,S.sliceRate p y⟫_ℝ := K_selfAdjoint _ _ _ _
  have hz₂ : ⟪K (J e) e y,x⟫_ℝ =⟪x,S.sliceRate p y⟫_ℝ := real_inner_comm _ _
  have hxy : ⟪K (J y) e e,x⟫_ℝ =_ := S.normalized_entry_gap hp hm y x hx
  have hyx : ⟪K (J x) e e,y⟫_ℝ =_ := S.normalized_entry_gap hp hm x y hy
  dsimp only at r₁ r₂ r₃
  simp only [hU,hxy,hyx,hz₁,hz₂,inner_zero_left,mul_zero,add_zero,sub_zero] at r₁ r₂ r₃
  exact ⟨by linear_combination r₃,by linear_combination r₁/2,by linear_combination r₂/2⟩

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

def tracePair (b c v w z : ℝ) :=
  (1/2-b-c)*z*(v+w)-(traceWeight b+traceWeight c)*v*w

theorem LowPair.trace_diagonal {b v z : ℝ}
    (h : LowPair b b ((1-2*b)*v) ((1-2*b)*v) z) (hb : -1≤ b) (hb' : b≤1/2) :
    traceWeight b*v=0 := by
  dsimp [traceWeight]
  linear_combination b/2*(h.diagonal hb hb').1

private theorem upper_trace_pair {b v w z : ℝ}
    (h : LowPair b (1/2) ((1-2*b)*v) ((1-2*(1/2))*w) z) (hb : b≤1/2) :
    tracePair b (1/2) v w z=0 ∧ (1-2*b)*v=0 ∧ z=0 := by
  norm_num at h
  obtain ⟨hx,hz⟩ := h.upper hb
  refine ⟨?_,hx,hz⟩
  dsimp only [tracePair,traceWeight]
  rw [hz]
  linear_combination -b*w/2*hx

theorem LowPair.trace_pair {b c v w z : ℝ}
    (h : LowPair b c ((1-2*b)*v) ((1-2*c)*w) z)
    (hb : -1≤ b) (hc : -1≤ c) (hb' : b≤1/2) (hc' : c≤1/2) :
    0≤ tracePair b c v w z ∧ (tracePair b c v w z=0 → (1-2*b)*v=0 ∧ (1-2*c)*w=0 ∧ z=0) := by
  rcases eq_or_lt_of_le hc' with rfl|hc₀
  · obtain ⟨hp,hx,hz⟩ := upper_trace_pair h hb'
    exact ⟨hp.ge,fun _ ↦ ⟨hx,by norm_num,hz⟩⟩
  rcases eq_or_lt_of_le hb' with rfl|hb₀
  · obtain ⟨hp,hy,hz⟩ := upper_trace_pair h.swap hc'
    have hh : tracePair (1/2) c v w z=tracePair c (1/2) w v z := by unfold tracePair; ring
    exact ⟨(hh.trans hp).ge,fun _ ↦ ⟨by norm_num,hy,hz⟩⟩
  have hg : 0<(1-2*b)*(1-2*c) := mul_pos (by linarith) (by linarith)
  have he : weightedPairNumerator b c ((1-2*b)*v) ((1-2*c)*w) z=
      ((1-2*b)*(1-2*c))*tracePair b c v w z := by unfold weightedPairNumerator tracePair; ring
  by_cases hn : (1-2*b)*v=0 ∧ (1-2*c)*w=0 ∧ z=0
  · have hv := (mul_eq_zero.mp hn.1).resolve_left (by linarith)
    have hw := (mul_eq_zero.mp hn.2.1).resolve_left (by linarith)
    exact ⟨by simp [tracePair,hv,hw],fun _ ↦ hn⟩
  · have hp := h.weighted_pos hb hc hb₀ hc₀ hn
    rw [he] at hp
    have ht := pos_of_mul_pos_right hp hg.le
    exact ⟨ht.le,fun h₀ ↦ (ht.ne' h₀).elim⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ} {ι : Type*} [Fintype ι]

def operatorEntry (F : OrthonormalBasis ι ℝ (Space d)) (A : ((Space d) →L[ℝ] (Space d))) (i j : ι) := ⟪F i,A (F j)⟫_ℝ

def operatorTrace (A : ((Space d) →L[ℝ] (Space d))) := LinearMap.trace ℝ (Space d) A.toLinearMap

def weightedOperator (B : ((Space d) →L[ℝ] (Space d))) : ((Space d) →L[ℝ] (Space d)) := (1/2:ℝ) • B-B.comp B

def weightDerivative (B Z : ((Space d) →L[ℝ] (Space d))) : ((Space d) →L[ℝ] (Space d)) := (1/2:ℝ) • Z-(Z.comp B+B.comp Z)

theorem operatorTrace_in_basis (F : OrthonormalBasis ι ℝ (Space d)) (A : ((Space d) →L[ℝ] (Space d))) :
    operatorTrace A=∑ i, operatorEntry F A i i :=
  LinearMap.trace_eq_sum_inner _ F

theorem operatorEntry_comp (F : OrthonormalBasis ι ℝ (Space d)) (L M : ((Space d) →L[ℝ] (Space d))) (i j : ι) :
    operatorEntry F (L.comp M) i j=∑ k, operatorEntry F L i k*operatorEntry F M k j := by
  change ⟪F i,L (M (F j))⟫_ℝ =_
  conv_lhs => rw [← F.sum_repr' (M (F j)),map_sum,inner_sum]
  simp only [map_smul,real_inner_smul_right,operatorEntry,mul_comm]

theorem operatorEntry_weight_left (F : OrthonormalBasis ι ℝ (Space d)) (B A : ((Space d) →L[ℝ] (Space d))) (b : ι → ℝ)
    (hs : ∀ x y, ⟪x,B y⟫_ℝ =⟪B x,y⟫_ℝ) (he : ∀ i, B (F i)=b i • F i) (i j : ι) :
    operatorEntry F ((weightedOperator B).comp A) i j=traceWeight (b i)*operatorEntry F A i j := by
  simp only [weightedOperator,operatorEntry,ContinuousLinearMap.comp_apply,sub_apply,
    smul_apply,inner_sub_right,real_inner_smul_right,hs,he,map_smul,real_inner_smul_left,traceWeight]
  ring

theorem operatorEntry_weight_rate (F : OrthonormalBasis ι ℝ (Space d)) (B Z : ((Space d) →L[ℝ] (Space d))) (b : ι → ℝ)
    (hs : ∀ x y, ⟪x,B y⟫_ℝ =⟪B x,y⟫_ℝ) (he : ∀ i, B (F i)=b i • F i) (i j : ι) :
    operatorEntry F (weightDerivative B Z) i j=(1/2-b i-b j)*operatorEntry F Z i j := by
  simp only [weightDerivative,operatorEntry,ContinuousLinearMap.comp_apply,sub_apply,
    add_apply,smul_apply,inner_sub_right,inner_add_right,real_inner_smul_right,
    he,hs,real_inner_smul_left,map_smul]
  ring

theorem hasDerivAt_operatorTrace (F : OrthonormalBasis ι ℝ (Space d)) {A : ℝ → ((Space d) →L[ℝ] (Space d))} {A' : ((Space d) →L[ℝ] (Space d))} {t : ℝ}
    (ha : HasDerivAt A A' t) : HasDerivAt (fun r ↦ operatorTrace (A r)) (operatorTrace A') t := by
  simp only [operatorTrace_in_basis F]
  apply HasDerivAt.fun_sum
  intro i _
  have ha' := ha.clm_apply (hasDerivAt_const t (F i))
  simpa only [operatorEntry,map_zero,add_zero,inner_zero_left,zero_add] using
    (hasDerivAt_const t (F i)).inner ℝ ha'

theorem hasDerivAt_weightedOperator {B : ℝ → ((Space d) →L[ℝ] (Space d))} {Z : ((Space d) →L[ℝ] (Space d))} {t : ℝ} (hb : HasDerivAt B Z t) :
    HasDerivAt (fun r ↦ weightedOperator (B r)) (weightDerivative (B t) Z) t :=
  (hb.fun_const_smul (1/2:ℝ)).fun_sub (hb.clm_comp hb)

theorem weighted_trace_equation (F : OrthonormalBasis ι ℝ (Space d)) (B A Z : ((Space d) →L[ℝ] (Space d))) (b : ι → ℝ)
    (hs : ∀ x y, ⟪x,B y⟫_ℝ =⟪B x,y⟫_ℝ) (he : ∀ i, B (F i)=b i • F i)
    (hz : ∀ i j, operatorEntry F Z i j=operatorEntry F Z j i)
    (ht : operatorTrace ((weightDerivative B Z).comp A+(weightedOperator B).comp (-(A.comp A)))=0) :
    ∑ i, ∑ j, tracePair (b i) (b j) (operatorEntry F A i j) (operatorEntry F A j i) (operatorEntry F Z i j)=0 := by
  classical
  let v := operatorEntry F A
  let z := operatorEntry F Z
  let w := fun i j ↦ (1/2-b i-b j)*z i j*v j i-traceWeight (b i)*v i j*v j i
  have hdiag (i : ι) : operatorEntry F ((weightDerivative B Z).comp A+(weightedOperator B).comp (-(A.comp A))) i i =
      ∑ j, w i j := by
    change ⟪F i,((weightDerivative B Z).comp A+(weightedOperator B).comp (-(A.comp A))) (F i)⟫_ℝ =_
    rw [add_apply,inner_add_right]
    change operatorEntry F ((weightDerivative B Z).comp A) i i +
      operatorEntry F ((weightedOperator B).comp (-(A.comp A))) i i=_
    rw [operatorEntry_comp,operatorEntry_weight_left F B _ b hs he]
    have hneg : operatorEntry F (-(A.comp A)) i i = -operatorEntry F (A.comp A) i i := by simp [operatorEntry]
    rw [hneg,operatorEntry_comp,mul_neg,Finset.mul_sum,← sub_eq_add_neg,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [operatorEntry_weight_rate F B Z b hs he]
    dsimp only [v,w,z]
    ring
  rw [operatorTrace_in_basis F] at ht
  simp only [hdiag] at ht
  have hswap : (∑ i, ∑ j, w j i)=0 := by rw [Finset.sum_comm]; exact ht
  have hpair (i j : ι) : tracePair (b i) (b j) (v i j) (v j i) (z i j)=w i j+w j i := by
    have hsym : z j i=z i j := hz j i
    dsimp only [tracePair,w]
    rw [hsym]
    ring
  change (∑ i, ∑ j, tracePair (b i) (b j) (v i j) (v j i) (z i j))=0
  simp only [hpair,Finset.sum_add_distrib,ht,hswap,add_zero]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ}

structure RulingFrame (S : LiftedSection d) (p : (Space d)) (ι : Type*) [Fintype ι] where
  basis : OrthonormalBasis ι ℝ (Space d)
  axial : ι
  value : ι → ℝ
  axis_eq : basis axial=S.axis p
  eigen : ∀ i, S.axisSlice p (basis i)=value i • basis i
  bounds : ∀ i, i≠axial → -1≤ value i ∧ value i≤1/2

theorem exists_ruling_frame (S : LiftedSection d) {p : (Space d)} (hp : p ∈ S.domain) (hm : S.Maximizes p) :
    ∃ n : ℕ, Nonempty (RulingFrame S p (Unit ⊕ Fin n)) := by
  let f : Unit → (Space d) := fun _ ↦ S.axis p
  let a : Unit → ℝ := fun _ ↦ 1
  have hon : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i; cases j
    simp [f,S.unit p hp]
  have he (i : Unit) : (S.axisSlice p).toLinearMap (f i)=a i • f i := S.normalized_axis hp
  obtain ⟨n,B,s,hi,ho⟩ := extend_orthonormal_eigenvectors (S.axisSlice p).toLinearMap (K_selfAdjoint _ _) f a hon he
  let eig : Unit ⊕ Fin n → ℝ := Sum.elim a s
  have ha := S.positive p hp
  have hmax (w : (Space d)) (hw : ‖w‖=1) : ⟪K (S.cubic p) w w,w⟫_ℝ ≤1 := by
    rw [cubic,K_smul_coeff,real_inner_smul_left]
    calc
      _ ≤ (S.a p)⁻¹*S.a p := mul_le_mul_of_nonneg_left (hm w hw) (inv_nonneg.mpr ha.le)
      _ = 1 := inv_mul_cancel₀ ha.ne'
  have hax : ⟪K (S.cubic p) (S.axis p) (S.axis p),S.axis p⟫_ℝ =1 := by
    rw [S.normalized_axis hp,one_smul,real_inner_self_eq_norm_sq,S.unit p hp,one_pow]
  refine ⟨n,⟨B,.inl (),eig,hi (),?_,?_⟩⟩
  · rintro (i|i)
    · rw [hi]; exact S.normalized_axis hp
    · exact ho i
  · rintro (i|i) hne
    · cases i; exact (hne rfl).elim
    · have hw := B.orthonormal.norm_eq_one (.inr i)
      have horth : ⟪S.axis p,B (.inr i)⟫_ℝ =0 := by
        rw [← show B (.inl ())=S.axis p from hi ()]
        exact B.orthonormal.inner_eq_zero (by simp)
      have h := maximizing_axis_spectral_bounds (by norm_num : (0:ℝ)≤1) hmax (S.unit p hp) hw horth hax
      have heig : K (S.cubic p) (S.axis p) (B (.inr i))=s i • B (.inr i) := ho i
      change -1≤ s i ∧ s i≤1/2
      simpa only [heig,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] using h

namespace RulingFrame
variable {S : LiftedSection d} {p : Space d} {ι : Type*} [Fintype ι] (F : RulingFrame S p ι)

def slope := operatorEntry F.basis (fderiv ℝ S.axis p)
def rate := operatorEntry F.basis (S.sliceRate p)

theorem symm_rate (i j : ι) : F.rate i j=F.rate j i := by
  change ⟪F.basis i,K _ _ (F.basis j)⟫_ℝ =⟪F.basis j,K _ _ (F.basis i)⟫_ℝ
  rw [← K_selfAdjoint,real_inner_comm]

theorem pair_equations [ScalarJetAmplitude] (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (i j : ι) :
    LowPair (F.value i) (F.value j) ((1-2*F.value i)*F.slope i j) ((1-2*F.value j)*F.slope j i) (F.rate i j) :=
  S.ruling_low_pair hp hm _ _ (F.eigen i) (F.eigen j)

theorem axial_entries [ScalarJetAmplitude] (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (i : ι) :
    F.slope F.axial i=0 ∧ F.slope i F.axial=0 ∧ F.rate i F.axial=0 := by
  constructor
  · change ⟪F.basis F.axial,fderiv ℝ S.axis p (F.basis i)⟫_ℝ =0
    rw [F.axis_eq,real_inner_comm]; exact S.axis_derivative_transverse hp _
  constructor
  · change ⟪F.basis i,fderiv ℝ S.axis p (F.basis F.axial)⟫_ℝ =0
    rw [F.axis_eq,S.straight_axis hp hm,inner_zero_right]
  · change ⟪F.basis i,K (S.normalizedJet p (S.axis p)) (S.axis p) (F.basis F.axial)⟫_ℝ =0
    rw [F.axis_eq,S.normalizedJet_axial hp hm,inner_zero_right]

theorem weighted_diagonal_zero [ScalarJetAmplitude] (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (i : ι) :
    traceWeight (F.value i)*F.slope i i=0 := by
  by_cases hi : i=F.axial
  · subst i; rw [(F.axial_entries hp hm F.axial).1,mul_zero]
  · exact (F.pair_equations hp hm i i).trace_diagonal (F.bounds i hi).1 (F.bounds i hi).2

theorem pair_sign [ScalarJetAmplitude] (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (i j : ι) :
    let t := tracePair (F.value i) (F.value j) (F.slope i j) (F.slope j i) (F.rate i j)
    0≤ t ∧ (t=0 → (1-2*F.value i)*F.slope i j=0 ∧ (1-2*F.value j)*F.slope j i=0 ∧ F.rate i j=0) := by
  dsimp only
  by_cases hi : i=F.axial
  · subst i
    obtain ⟨h₁,h₂,h₃⟩ := F.axial_entries hp hm j
    rw [F.symm_rate F.axial j,h₁,h₂,h₃]
    simp [tracePair]
  by_cases hj : j=F.axial
  · subst j
    obtain ⟨h₁,h₂,h₃⟩ := F.axial_entries hp hm i
    rw [h₁,h₂,h₃]
    simp [tracePair]
  exact (F.pair_equations hp hm i j).trace_pair (F.bounds i hi).1 (F.bounds j hj).1
    (F.bounds i hi).2 (F.bounds j hj).2

end RulingFrame
end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem hasDerivAt_normalized_cubic [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (l : (Space d)) :
    HasDerivAt (S.cubic ∘ displacementLine p l) (S.normalizedJet p l) 0 := by
  let line := displacementLine p l
  have ha : ContDiffAt ℝ ∞ S.a p := (contDiffOn_sectionValue S.smooth S.smoothAxis).contDiffAt (S.isOpen.mem_nhds hp)
  have dc := differentiableAlongLine ((S.smooth.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)) l
  have da := differentiableAlongLine (ha.differentiableAt (by simp)) l
  rw [S.stationary_value hp hm,zero_apply] at da
  have hn : (S.a ∘ displacementLine p l) 0≠0 := by
    rw [Function.comp_apply,displacementLine_zero]; exact (S.positive p hp).ne'
  have di := da.fun_inv hn
  simp only [neg_zero,zero_div] at di
  have h := di.fun_smul dc
  change HasDerivAt (S.cubic ∘ displacementLine p l)
    (((S.a (displacementLine p l 0))⁻¹) • fderiv ℝ S.field p l + (0:ℝ) • S.field (displacementLine p l 0)) 0 at h
  simpa only [displacementLine_zero,zero_smul,add_zero,normalizedJet,smul_apply] using h

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem hasDerivAt_axisSlice [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    HasDerivAt (S.axisSlice ∘ displacementLine p (S.axis p)) (S.sliceRate p) 0 := by
  let e := S.axis p
  let line := displacementLine p e
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) := (cubicSubspace d).subtypeL
  have dc := S.hasDerivAt_normalized_cubic hp hm e
  change HasDerivAt (S.cubic ∘ line) (S.normalizedJet p e) 0 at dc
  have hi := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := Cubic d) (F := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d)))
    (x := (S.cubic ∘ line) 0) inc
  have dj : HasDerivAt (inc ∘ (S.cubic ∘ line)) (inc (S.normalizedJet p e)) 0 :=
    HasFDerivAt.comp_hasDerivAt («E» := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) (F := Cubic d) 0 hi dc
  have de := differentiableAlongLine ((S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)) (S.axis p)
  rw [S.straight_axis hp hm] at de
  have h := dj.clm_apply de
  simp only [Function.comp_apply,line,displacementLine_zero,map_zero,add_zero] at h
  exact h

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem hasDerivAt_axisSlope [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    let A := fderiv ℝ S.axis p
    HasDerivAt (fderiv ℝ S.axis ∘ displacementLine p (S.axis p)) (-(A.comp A)) 0 := by
  dsimp only
  have he := S.smoothAxis.contDiffAt (S.isOpen.mem_nhds hp)
  have hA : ContDiffAt ℝ 1 (fderiv ℝ S.axis) p := he.fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have h := differentiableAlongLine (hA.differentiableAt (by norm_num)) (S.axis p)
  have hr : fderiv ℝ (fderiv ℝ S.axis) p (S.axis p)= -((fderiv ℝ S.axis p).comp (fderiv ℝ S.axis p)) := by
    ext l : 1
    exact S.axis_riccati hp hm l
  rwa [hr] at h

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem operator_zero_of_entries (F : OrthonormalBasis ι ℝ (Space d)) {A : ((Space d) →L[ℝ] (Space d))} (h : ∀ i j, operatorEntry F A i j=0) : A=0 := by
  have hj (j : ι) : A (F j)=0 := by
    rw [← F.sum_repr' (A (F j))]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [show ⟪F i,A (F j)⟫_ℝ =0 from h i j,zero_smul]
  ext l : 1
  change A l=0
  rw [← F.sum_repr' l,map_sum]
  simp only [map_smul,hj,smul_zero,Finset.sum_const_zero]

namespace LiftedSection
variable (S : LiftedSection d)

theorem weighted_trace_zero [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    operatorTrace ((weightedOperator (S.axisSlice p)).comp (fderiv ℝ S.axis p))=0 := by
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp (hm p hp)
  rw [operatorTrace_in_basis F.basis]
  apply Finset.sum_eq_zero
  intro i _
  rw [operatorEntry_weight_left F.basis (S.axisSlice p) (fderiv ℝ S.axis p) F.value (fun x y ↦ (K_selfAdjoint _ _ x y).symm) F.eigen]
  exact F.weighted_diagonal_zero hp hm i

theorem weighted_trace_derivative_zero [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    let B := S.axisSlice p
    let Z := S.sliceRate p
    let A := fderiv ℝ S.axis p
    operatorTrace ((weightDerivative B Z).comp A+(weightedOperator B).comp (-(A.comp A)))=0 := by
  let line := displacementLine p (S.axis p)
  let B := S.axisSlice ∘ line
  let A := fderiv ℝ S.axis ∘ line
  have h₀ : line 0=p := displacementLine_zero _ _
  have hn₀ : S.domain ∈ 𝓝 (line 0) := by rw [h₀]; exact S.isOpen.mem_nhds hp
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ S.domain := (hasDerivAt_displacementLine p (S.axis p)).continuousAt hn₀
  have hB : HasDerivAt B (S.sliceRate p) 0 := S.hasDerivAt_axisSlice hp hm
  have hA : HasDerivAt A (-((fderiv ℝ S.axis p).comp (fderiv ℝ S.axis p))) 0 := S.hasDerivAt_axisSlope hp hm
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp (hm p hp)
  have h := hasDerivAt_operatorTrace F.basis ((hasDerivAt_weightedOperator hB).clm_comp hA)
  have hz : HasDerivAt (fun t ↦ operatorTrace ((weightedOperator (B t)).comp (A t))) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq <| hn.mono fun _ ht ↦ S.weighted_trace_zero ht hm
  simpa only [B,A,Function.comp_apply,h₀] using h.unique hz

theorem ruling_entries_zero [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q)
    (F : RulingFrame S p ι) (i j : ι) : (1-2*F.value i)*F.slope i j=0 ∧ F.rate i j=0 := by
  let t := fun i j ↦ tracePair (F.value i) (F.value j) (F.slope i j) (F.slope j i) (F.rate i j)
  have hpos (i j : ι) : 0≤ t i j := (F.pair_sign hp hm i j).1
  have hz : ∑ i, ∑ j, t i j=0 := weighted_trace_equation F.basis _ _ _ F.value
    (fun x y ↦ (K_selfAdjoint _ _ x y).symm) F.eigen F.symm_rate (S.weighted_trace_derivative_zero hp hm)
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hpos i j))).mp hz i (Finset.mem_univ i)
  have hentry := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hpos i k)).mp hrow j (Finset.mem_univ j)
  have h := (F.pair_sign hp hm i j).2 hentry
  exact ⟨h.1,h.2.2⟩

theorem weighted_ruling [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    (∀ l, K (fderiv ℝ S.field p l) (S.axis p) (S.axis p)=0) ∧
    (∀ l, S.axisSlice p (fderiv ℝ S.axis p l)=(1/2:ℝ) • fderiv ℝ S.axis p l) ∧
    S.sliceRate p=0 := by
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp (hm p hp)
  let e := S.axis p
  let L : ((Space d) →L[ℝ] (Space d)) := ((ContinuousLinearMap.apply ℝ (Space d) e).comp
    ((ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) e).comp (cubicSubspace d).subtypeL)).comp (S.normalizedJet p)
  have hL : L=0 := by
    apply operator_zero_of_entries F.basis
    intro i j
    change ⟪F.basis i,K (S.normalizedJet p (F.basis j)) e e⟫_ℝ =0
    rw [real_inner_comm,S.normalized_entry_gap hp hm _ _ (F.eigen i)]
    exact (S.ruling_entries_zero hp hm F i j).1
  have hjet (l : (Space d)) : K (S.normalizedJet p l) e e=0 := congrArg (fun A : ((Space d) →L[ℝ] (Space d)) ↦ A l) hL
  refine ⟨?_,?_,operator_zero_of_entries F.basis (fun i j ↦ (S.ruling_entries_zero hp hm F i j).2)⟩
  · intro l
    have h := hjet l
    simp only [normalizedJet,smul_apply,K_smul_coeff] at h
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (S.positive _ hp).ne')
  · intro l
    have h := S.normalized_critical_derivative hp hm l
    change K (S.normalizedJet p l) e e=_ at h
    rw [hjet] at h
    linear_combination (norm := module) (1/2:ℝ) • h

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set MeasureTheory
namespace EuclideanMidpointRigidity.PathIntegral

abbrev Time := Icc (0:ℝ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def extend (f : C(Time,E)) (t : ℝ) : E := f (projIcc 0 1 zero_le_one t)

theorem continuous_extend (f : C(Time,E)) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

theorem extend_mem (f : C(Time,E)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    extend f t=f ⟨t,ht⟩ := by simp [extend,projIcc_of_mem,ht]

def primitive (f : C(Time,E)) (t : ℝ) : E := ∫ s in (0:ℝ)..t, extend f s

theorem hasDerivAt_primitive (f : C(Time,E)) (t : ℝ) : HasDerivAt (primitive f) (extend f t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_extend f).intervalIntegrable _ _)
    (continuous_extend f).aestronglyMeasurable.stronglyMeasurableAtFilter (continuous_extend f).continuousAt

theorem continuous_primitive (f : C(Time,E)) : Continuous (primitive f) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitive f t).continuousAt

theorem primitive_add (f g : C(Time,E)) (t : ℝ) : primitive (f+g) t=primitive f t+primitive g t :=
  intervalIntegral.integral_add ((continuous_extend f).intervalIntegrable _ _) ((continuous_extend g).intervalIntegrable _ _)

theorem primitive_smul (r : ℝ) (f : C(Time,E)) (t : ℝ) : primitive (r • f) t=r • primitive f t :=
  intervalIntegral.integral_smul r _

def integration : C(Time,E) →L[ℝ] C(Time,E) := by
  let L : C(Time,E) →ₗ[ℝ] C(Time,E) := {
    toFun := fun f ↦ ⟨fun s ↦ primitive f s,(continuous_primitive f).comp continuous_subtype_val⟩
    map_add' := fun f g ↦ ContinuousMap.ext fun t ↦ primitive_add f g t
    map_smul' := fun r f ↦ ContinuousMap.ext fun t ↦ primitive_smul r f t }
  refine L.mkContinuous 1 (fun f ↦ ?_)
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro t
  change ‖∫ s in (0:ℝ)..t.val, extend f s‖ ≤ ‖f‖
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := t.val)
    (f := extend f) (C := ‖f‖) (fun s _ ↦ f.norm_coe_le_norm _)
  rw [sub_zero,abs_of_nonneg t.property.1] at h
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg f)])

end EuclideanMidpointRigidity.PathIntegral

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def flowResidual (f : C(E,E)) (q : (E × ℝ) × (C(Time,E))) : (C(Time,E)) :=
  q.2 - ContinuousMap.const Time q.1.1 - q.1.2 • integration (f.comp q.2)

theorem contDiff_flowResidual (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) :
    ContDiff ℝ ∞ (flowResidual f) := by
  have hi : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  let constPath : E →L[ℝ] (C(Time,E)) := ContinuousLinearMap.const ℝ Time
  have hc : ContDiff ℝ ∞ (ContinuousMap.const Time : E → (C(Time,E))) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := E) (F := (C(Time,E))) constPath
  have hA : ContDiff ℝ ∞ (fun q : (E × ℝ) × (C(Time,E)) ↦ integration (f.comp q.2)) :=
    (integration (E := E)).contDiff.comp ((postcomp_contDiff f hf).comp contDiff_snd)
  exact (contDiff_snd.sub (hc.comp hi)).sub (ht.smul hA)

theorem smooth_flow_paths (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) (p : E) :
    ∃ (V : Set (E × ℝ)) (s : E × ℝ → (C(Time,E))), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ s V ∧
      (∀ q ∈ V, s q=ContinuousMap.const Time q.1+q.2 • integration (f.comp (s q))) ∧
      ∀ q ∈ V, (fderiv ℝ (flowResidual f) (q,s q) ∘L .inr ℝ (E × ℝ) (C(Time,E))).IsInvertible := by
  let u : (E × ℝ) × (C(Time,E)) := ((p,0),ContinuousMap.const Time p)
  let R := flowResidual f
  let L := fun v : (E × ℝ) × (C(Time,E)) ↦ fderiv ℝ R v ∘L .inr ℝ (E × ℝ) (C(Time,E))
  have hr := contDiff_flowResidual f hf
  have hL : Continuous L := (hr.continuous_fderiv (by decide)).clm_comp continuous_const
  let O := L ⁻¹' {T : (C(Time,E)) →L[ℝ] (C(Time,E)) | T.IsInvertible}
  have hO : IsOpen O := ContinuousLinearEquiv.isOpen.preimage hL
  have hu : u ∈ O := by
    have hcomp := ((hr.differentiable (by decide) u).hasFDerivAt).comp u.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) u.1 u.2)
    have hid : HasFDerivAt (fun Z : (C(Time,E)) ↦ flowResidual f (u.1,Z)) (ContinuousLinearMap.id ℝ (C(Time,E))) u.2 := by
      simpa [flowResidual,u] using (hasFDerivAt_id u.2).sub_const (ContinuousMap.const Time p)
    have he : L u=ContinuousLinearMap.id ℝ (C(Time,E)) := hcomp.unique hid
    change (L u).IsInvertible
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℝ (C(Time,E)),rfl⟩
  obtain ⟨V,D,s,hV,hD,huD,hs,hsol,hgraph⟩ := smooth_implicit_patch hO hr.contDiffOn
    (fun v hv ↦ (show (L v).IsInvertible from hv)) hu
  have hpV := (hgraph u huD).1
  have hsu : s (p,0)=ContinuousMap.const Time p := (hgraph u huD).2 rfl
  have hR₀ : R u=0 := by simp [R,u,flowResidual]
  let V' := V ∩ (fun q ↦ (q,s q)) ⁻¹' O
  have hV' : IsOpen V' := (continuousOn_id.prodMk hs.continuousOn).isOpen_inter_preimage hV hO
  refine ⟨V',s,hV',⟨hpV,by change ((p,0),s (p,0)) ∈ O; rwa [hsu]⟩,hs.mono inter_subset_left,?_,fun q hq ↦ hq.2⟩
  intro q hq
  have he := (hsol q hq.1).trans hR₀
  change s q-ContinuousMap.const Time q.1-q.2 • integration (f.comp (s q))=0 at he
  exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem smooth_autonomous_unique {F : E → E} (hF : ContDiff ℝ 1 F) {a b : ℝ → E}
    (ha : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt a (F (a r)) r)
    (hb : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt b (F (b r)) r) (h₀ : a 0=b 0) :
    EqOn a b (Icc (0:ℝ) 1) := by
  have hca := HasDerivAt.continuousOn ha
  have hcb := HasDerivAt.continuousOn hb
  let S := a '' Icc (0:ℝ) 1 ∪ b '' Icc (0:ℝ) 1
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hca).union (isCompact_Icc.image_of_continuousOn hcb)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS hF.locallyLipschitz.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ F) (s := fun _ ↦ S) (fun _ _ ↦ hK) hca
    (fun r hr ↦ (ha r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ Or.inl (mem_image_of_mem a (Ico_subset_Icc_self hr))) hcb
    (fun r hr ↦ (hb r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr ↦ Or.inr (mem_image_of_mem b (Ico_subset_Icc_self hr))) h₀

def flowCurve (f : C(E,E)) (y : E) (τ : ℝ) (Z : (C(Time,E))) (r : ℝ) : E := y+τ • primitive (f.comp Z) r

theorem flowCurve_at {f : C(E,E)} {y : E} {τ : ℝ} {Z : (C(Time,E))}
    (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z)) (r : Time) : flowCurve f y τ Z r=Z r := by
  exact (congrArg (fun curve : C(Time,E) ↦ curve r) hZ).symm

theorem flowCurve_derivative {f : C(E,E)} {y : E} {τ : ℝ} {Z : (C(Time,E))}
    (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z)) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    HasDerivAt (flowCurve f y τ Z) (τ • f (flowCurve f y τ Z r)) r := by
  have h := ((hasDerivAt_primitive (f.comp Z) r).fun_const_smul τ).const_add y
  rw [extend_mem _ hr] at h
  have hv : flowCurve f y τ Z r=Z ⟨r,hr⟩ := flowCurve_at hZ (⟨r,hr⟩ : Time)
  rw [hv]
  exact h

theorem flowCurve_scale (f : C(E,E)) (hf : ContDiff ℝ 1 (f : E → E)) {y : E} {τ k : ℝ}
    (hk : k ∈ Icc (0:ℝ) 1) {Z Z' : (C(Time,E))} (hZ : Z=ContinuousMap.const Time y+τ • integration (f.comp Z))
    (hZ' : Z'=ContinuousMap.const Time y+(k*τ) • integration (f.comp Z')) :
    Z' (⟨1,by simp⟩ : Time)=flowCurve f y τ Z k := by
  let a := flowCurve f y (k*τ) Z'
  let b := fun r ↦ flowCurve f y τ Z (k*r)
  have hb (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : HasDerivAt b ((k*τ) • f (b r)) r := by
    have hm : k*r ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hk.1 hr.1,(mul_le_of_le_one_right hk.1 hr.2).trans hk.2⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ k*s) k r := by simpa using (hasDerivAt_id r).const_mul k
    have h := (flowCurve_derivative hZ hm).scomp r hlin
    simpa [b,Function.comp_def,smul_smul] using h
  have ha : ∀ r ∈ Icc (0:ℝ) 1, HasDerivAt a ((k*τ) • f (a r)) r := fun r hr ↦ flowCurve_derivative hZ' hr
  have h₀ : a 0=b 0 := by simp [a,b,flowCurve,primitive]
  have he := smooth_autonomous_unique (hf.const_smul (k*τ)) ha hb h₀ (x := 1) (by simp)
  simpa only [a,b,mul_one,flowCurve_at hZ' (⟨1,by simp⟩ : Time)] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open PathIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem smooth_autonomous_flow (f : C(E,E)) (hf : ContDiff ℝ ∞ (f : E → E)) (p : E) :
    ∃ (V : Set (E × ℝ)) (Φ : E × ℝ → E), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ Φ V ∧
      (∀ y, (y,0) ∈ V → Φ (y,0)=y) ∧
      ∀ q ∈ V, HasDerivAt (fun r ↦ Φ (q.1,r)) (f (Φ q)) q.2 := by
  obtain ⟨V,s,hV,hp,hs,hsol,_⟩ := smooth_flow_paths f hf p
  let one : Time := ⟨1,by simp⟩
  let L : (C(Time,E)) →L[ℝ] E := ContinuousMap.evalCLM ℝ one
  let Φ := fun q ↦ L (s q)
  have hph : ContDiffOn ℝ ∞ Φ V := L.contDiff.comp_contDiffOn hs
  have hs₀ (y : E) (hy : (y,0) ∈ V) : s (y,0)=ContinuousMap.const Time y := by simpa using hsol (y,0) hy
  have h₀ (y : E) (hy : (y,0) ∈ V) : Φ (y,0)=y := by change s (y,0) one=y; rw [hs₀ y hy]; rfl
  refine ⟨V,Φ,hV,hp,hph,h₀,?_⟩
  rintro ⟨y,τ⟩ hq
  let g := fun r ↦ Φ (y,r)
  have hline : ContDiff ℝ ∞ (fun r : ℝ ↦ (y,r)) := contDiff_const.prodMk contDiff_id
  have hsc : ContDiffAt ℝ ∞ (fun r ↦ s (y,r)) τ :=
    (hs.contDiffAt (hV.mem_nhds hq)).comp τ hline.contDiffAt
  have hgc : ContDiffAt ℝ ∞ g τ := L.contDiff.contDiffAt.comp τ hsc
  change HasDerivAt g (f (g τ)) τ
  by_cases ht : τ=0
  · subst τ
    let A := fun r ↦ L (integration (f.comp (s (y,r))))
    have hA : ContDiffAt ℝ ∞ A 0 := L.contDiff.contDiffAt.comp 0 ((integration (E := E)).contDiff.contDiffAt.comp 0
      ((postcomp_contDiff f hf).contDiffAt.comp 0 hsc))
    have he : g =ᶠ[𝓝 0] fun r ↦ y+r • A r := by
      filter_upwards [hline.continuous.continuousAt (hV.mem_nhds hq)] with r hr
      exact congrArg (fun a : (C(Time,E)) ↦ a one) (hsol (y,r) hr)
    have hpA : A 0=f y := by
      change primitive (f.comp (s (y,0))) 1=f y
      rw [hs₀ y hq]
      simp [primitive,extend]
    have h := (((hasDerivAt_id (0:ℝ)).smul (hA.differentiableAt (by decide)).hasDerivAt).const_add y)
    have hg₀ : g 0=y := h₀ y hq
    rw [hg₀]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa [hpA,Function.id_def] using h
  · have h₁ : ContDiff ℝ 1 (f : E → E) := hf.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)
    have hg := (hgc.differentiableAt (by simp)).hasDerivAt
    have hlin : HasDerivAt (fun r : ℝ ↦ r*τ) τ 1 := by simpa using (hasDerivAt_id (1:ℝ)).mul_const τ
    have hd : HasDerivAt g (deriv g τ) (1*τ) := by simpa using hg
    have hleft := hd.scomp 1 hlin
    have hj : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    have hnear : ∀ᶠ r in 𝓝 (1:ℝ), (y,r*τ) ∈ V := by
      have hc : Continuous (fun r : ℝ ↦ (y,r*τ)) := continuous_const.prodMk (continuous_id.mul continuous_const)
      apply hc.continuousAt (hV.mem_nhds _)
      simpa using hq
    have heq : (fun r ↦ g (r*τ)) =ᶠ[𝓝[Icc (0:ℝ) 1] 1] flowCurve f y τ (s (y,τ)) := by
      filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with r hr hv
      exact flowCurve_scale f h₁ hr (hsol (y,τ) hq) (hsol (y,r*τ) hv)
    have hcurve := flowCurve_derivative (hsol (y,τ) hq) hj
    have hat : flowCurve f y τ (s (y,τ)) 1=g τ := flowCurve_at (hsol _ hq) one
    rw [hat] at hcurve
    have hright := hcurve.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq hj
    have huniq := uniqueDiffOn_Icc_zero_one 1 hj
    have hv := (hleft.hasDerivWithinAt.derivWithin huniq).symm.trans (hright.derivWithin huniq)
    have hd' : deriv g τ=f (g τ) := by
      simpa only [smul_smul,inv_mul_cancel₀ ht,one_smul] using congrArg (fun v : E ↦ τ⁻¹ • v) hv
    rwa [hd'] at hg

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

theorem smooth_local_flow {W : Set E} (hW : IsOpen W) {f : E → E} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) :
    ∃ (V : Set (E × ℝ)) (Φ : E × ℝ → E), IsOpen V ∧ (p,0) ∈ V ∧ ContDiffOn ℝ ∞ Φ V ∧
      MapsTo Φ V W ∧ (∀ y, (y,0) ∈ V → Φ (y,0)=y) ∧
      ∀ q ∈ V, HasDerivAt (fun r ↦ Φ (q.1,r)) (f (Φ q)) q.2 := by
  obtain ⟨g,hg,heq⟩ := local_smooth_representative hW hf hp
  obtain ⟨U,hUeq,hU,hpU⟩ := mem_nhds_iff.mp (heq.and (hW.mem_nhds hp))
  obtain ⟨V,Φ,hV,hpV,hs,h₀,hd⟩ := smooth_autonomous_flow (⟨g,hg.continuous⟩ : C(E,E)) hg p
  let D := V ∩ Φ ⁻¹' U
  have hD : IsOpen D := hs.continuousOn.isOpen_inter_preimage hV hU
  refine ⟨D,Φ,hD,⟨hpV,by change Φ (p,0) ∈ U; rwa [h₀ p hpV]⟩,hs.mono inter_subset_left,
    fun q hq ↦ (hUeq hq.2).2,fun y hy ↦ h₀ y hy.1,?_⟩
  intro q hq
  rw [← (hUeq hq.2).1]
  exact hd q hq.1

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

private theorem constant_on_time_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {δ : ℝ} (hδ : 0<δ) (hd : ∀ t ∈ ball (0:ℝ) δ, HasDerivAt f 0 t)
    {t : ℝ} (ht : t ∈ ball (0:ℝ) δ) : f t=f 0 :=
  isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) δ).isPreconnected
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ (hd s hs).deriv) ht (mem_ball_self hδ)

namespace LiftedSection
variable (S : LiftedSection d)

theorem contDiffOn_axisSlice : ContDiffOn ℝ ∞ S.axisSlice S.domain := by
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) := (cubicSubspace d).subtypeL
  have ha : ContDiffOn ℝ ∞ S.a S.domain := contDiffOn_sectionValue S.smooth S.smoothAxis
  have hc : ContDiffOn ℝ ∞ S.cubic S.domain := (ha.inv (fun x hx ↦ (S.positive x hx).ne')).smul S.smooth
  have hh := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := Cubic d) (F := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) inc
  have hinc : ContDiffOn ℝ ∞ (inc ∘ S.cubic) S.domain := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := Cubic d) (G := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) hh hc
  exact hinc.clm_apply S.smoothAxis

theorem axial_slice_derivative_zero [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    fderiv ℝ S.axisSlice p (S.axis p)=0 := by
  have d₁ := differentiableAlongLine ((S.contDiffOn_axisSlice.contDiffAt (S.isOpen.mem_nhds hp)).differentiableAt (by simp)) (S.axis p)
  exact (d₁.unique (S.hasDerivAt_axisSlice hp hm)).trans (S.weighted_ruling hp hm).2.2

theorem local_straight_rulings [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    ∃ (U : Set (Space d)) (δ : ℝ), IsOpen U ∧ p ∈ U ∧ 0<δ ∧ ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) δ,
      let z := displacementLine y (S.axis y) t
      z ∈ S.domain ∧ S.axis z=S.axis y ∧ S.axisSlice z=S.axisSlice y ∧ S.a z=S.a y := by
  obtain ⟨V,Φ,hV,hpV,_,hmap,h₀,hd⟩ := smooth_local_flow S.isOpen S.smoothAxis hp
  obtain ⟨M,hM,N,hN,hMN⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds hpV)
  obtain ⟨U,hUM,hU,hpU⟩ := _root_.mem_nhds_iff.mp hM
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨U,δ,hU,hpU,hδ,?_⟩
  intro y hy
  let x := fun t : ℝ ↦ Φ (y,t)
  have hq (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : (y,t) ∈ V := hMN ⟨hUM hy,hδN ht⟩
  have hx (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : x t ∈ S.domain := hmap (hq t ht)
  have dx (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt x (S.axis (x t)) t := hd _ (hq t ht)
  have hx₀ : x 0=y := h₀ y (hq 0 (mem_ball_self hδ))
  have de (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt (S.axis ∘ x) 0 t := by
    have h := ((S.smoothAxis.contDiffAt (S.isOpen.mem_nhds (hx t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dx t ht)
    rwa [S.straight_axis (hx t ht) hm] at h
  have he (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : S.axis (x t)=S.axis y := by
    simpa only [Function.comp_apply,hx₀] using constant_on_time_ball hδ de ht
  have dline (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt (fun s ↦ x s-s • S.axis y) 0 t := by
    have h := (dx t ht).fun_sub ((hasDerivAt_id t).smul_const (S.axis y))
    simpa only [he t ht,one_smul,sub_self,id_eq] using h
  have dB (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt (S.axisSlice ∘ x) 0 t := by
    have h := ((S.contDiffOn_axisSlice.contDiffAt (S.isOpen.mem_nhds (hx t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dx t ht)
    rwa [S.axial_slice_derivative_zero (hx t ht) hm] at h
  have ha : ContDiffOn ℝ ∞ S.a S.domain := contDiffOn_sectionValue S.smooth S.smoothAxis
  have da (t : ℝ) (ht : t ∈ ball (0:ℝ) δ) : HasDerivAt (S.a ∘ x) 0 t := by
    have h := ((ha.contDiffAt (S.isOpen.mem_nhds (hx t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dx t ht)
    rwa [S.stationary_value (hx t ht) hm,zero_apply] at h
  intro t ht
  have h := constant_on_time_ball hδ dline ht
  simp only [hx₀,zero_smul,sub_zero] at h
  have hr : x t=displacementLine y (S.axis y) t := sub_eq_iff_eq_add.mp h
  dsimp only
  rw [← hr]
  exact ⟨hx t ht,he t ht,by simpa only [Function.comp_apply,hx₀] using constant_on_time_ball hδ dB ht,
    by simpa only [Function.comp_apply,hx₀] using constant_on_time_ball hδ da ht⟩

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

structure AxialChord (Ω : Set (Space d)) (C : (Space d) → Cubic d) (σ : ℝ) (p u : (Space d)) (h : ℝ) (B : ((Space d) →L[ℝ] (Space d))) : Prop where
  positive : 0< h
  inside : ∀ s ∈ Icc (-h) h, p+s • u ∈ Ω
  direction : B u=u
  slice : ∀ s ∈ Icc (-h) h, ∀ v, σ • K (C (p+s • u)) u v=B v
  stationary : ∀ s ∈ Icc (-h) h, ∀ l, K (fderiv ℝ C (p+s • u) l) u u=0

def axialPosition (p u : (Space d)) (h t : ℝ) := p+chordParameter h t • u
def axialVelocity (u : (Space d)) (h t : ℝ) := chordSpeed h t • u

namespace AxialChord
variable {Ω : Set (Space d)} {C : Space d → Cubic d} {σ : ℝ} {p u : Space d} {h : ℝ}
  {B : Space d →L[ℝ] Space d} (J : AxialChord Ω C σ p u h B)
include J

theorem geodesic : IsGeodesicSegment C σ (axialPosition p u h) (axialVelocity u h) := by
  constructor
  · intro t ht
    exact ((hasDerivAt_chordParameter J.positive.le ht).smul_const u).const_add p
  · intro t ht
    have he := (J.slice _ (chordParameter_bounds J.positive.le ht) u).trans J.direction
    have hd := (hasDerivAt_chordSpeed J.positive.le ht).smul_const u
    change HasDerivAt (fun s ↦ chordSpeed h s • u) (-σ • K (C (p+chordParameter h t • u)) (chordSpeed h t • u) (chordSpeed h t • u)) t
    apply hd.congr_deriv
    symm
    simp only [K_smul_left,K_smul_right,smul_smul]
    change _=(-(chordSpeed h t)^2) • u
    conv_rhs => rw [← he]
    module

theorem short {r : ℝ} (hx : h*‖u‖< r) (hv : (Real.exp (2*h)-1)*‖u‖< r) :
    IsShortGeodesic C σ p r (p+(-h) • u) (p+h • u) (axialPosition p u h) (axialVelocity u h) := by
  refine ⟨J.geodesic,by simp [axialPosition],by simp [axialPosition],?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := chordParameter_bounds J.positive.le ht
  obtain ⟨h₃,h₄⟩ := chordSpeed_bounds J.positive.le ht
  constructor
  · simpa only [axialPosition,add_sub_cancel_left,norm_smul,Real.norm_eq_abs] using
      (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h₁,h₂⟩) (norm_nonneg u)).trans_lt hx
  · simpa only [axialVelocity,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₃] using
      (mul_le_mul_of_nonneg_right h₄ (norm_nonneg u)).trans_lt hv

end AxialChord

namespace LiftedSection
variable (S : LiftedSection d)

theorem small_axial_chords [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    ∃ R>0, ∀ h ∈ Ioo (0:ℝ) R, ∀ σ : ℝ, σ=1 ∨ σ= -1 →
      AxialChord S.domain S.field σ p ((σ*(S.a p)⁻¹) • S.axis p) h (S.axisSlice p) := by
  obtain ⟨U,δ,_,hpU,hδ,hr⟩ := S.local_straight_rulings hp hm
  have ha : 0< S.a p := S.positive p hp
  refine ⟨δ*S.a p,mul_pos hδ ha,?_⟩
  intro h hh σ hσ
  let c := σ*(S.a p)⁻¹
  have hc : |c|=(S.a p)⁻¹ := by
    rcases hσ with h₁|h₁ <;> rw [show c=σ*(S.a p)⁻¹ from rfl,h₁] <;> simp [abs_of_pos ha]
  have hline (s : ℝ) (hs : s ∈ Icc (-h) h) :=
    hr p hpU (s*c) (show s*c ∈ ball (0:ℝ) δ by
      rw [mem_ball,Real.dist_0_eq_abs,abs_mul,hc,← div_eq_mul_inv]
      exact (div_lt_iff₀ ha).mpr ((abs_le.mpr hs).trans_lt hh.2))
  let y := fun s : ℝ ↦ p+s • (c • S.axis p)
  have hyd (s : ℝ) : displacementLine p (S.axis p) (s*c)=y s := by simp only [displacementLine,y,smul_smul]
  have hrule (s : ℝ) (hs : s ∈ Icc (-h) h) : y s ∈ S.domain ∧ S.axis (y s)=S.axis p ∧
      S.axisSlice (y s)=S.axisSlice p ∧ S.a (y s)=S.a p := by simpa only [hyd] using hline s hs
  refine ⟨hh.1,fun s hs ↦ (hrule s hs).1,?_,?_,?_⟩
  · rw [map_smul]
    exact congrArg (fun z : (Space d) ↦ (σ*(S.a p)⁻¹) • z) (by simpa only [one_smul] using S.normalized_axis hp :
      K (S.cubic p) (S.axis p) (S.axis p)=S.axis p)
  · intro s hs v
    obtain ⟨_,he,hB,ha'⟩ := hrule s hs
    have hsquare : σ*c=(S.a p)⁻¹ := by rcases hσ with h₁|h₁ <;> simp [c,h₁]
    change σ • K (S.field (y s)) (c • S.axis p) v=S.axisSlice p v
    rw [K_smul_left,smul_smul,hsquare,← hB]
    change _=K (S.cubic (y s)) (S.axis (y s)) v
    rw [cubic,K_smul_coeff,he,ha']
  · intro s hs l
    obtain ⟨hy,he,_,_⟩ := hrule s hs
    change K (fderiv ℝ S.field (y s) l) (c • S.axis p) (c • S.axis p)=0
    rw [K_smul_left,K_smul_right,← he,(S.weighted_ruling hy hm).1 l,smul_zero,smul_zero]

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {I E F : Type} [TopologicalSpace I] [CompactSpace I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def pathForceDerivative (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) (y : (C(I,E))) : (C(I,E)) →L[ℝ] (C(I,F)) :=
  pathApply ((⟨fderiv ℝ (f : E → F),hf.continuous_fderiv (by decide)⟩ : C(E,E →L[ℝ] F)).comp y)

theorem hasFDerivAt_pathForce (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) (y : (C(I,E))) :
    HasFDerivAt f.comp (pathForceDerivative f hf y) y := postcomp_hasFDerivAt (hf.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)) y

theorem dirichletInput_derivative (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) (y : (C(I,E))) :
    fderiv ℝ (dirichletInput G f) y = ContinuousLinearMap.id ℝ (C(I,E))-G.comp (pathForceDerivative f hf y) := by
  exact ((hasFDerivAt_id y).fun_sub (G.hasFDerivAt.comp y (hasFDerivAt_pathForce f hf y))).fderiv

theorem linearized_green_unique (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) {y : (C(I,E))}
    (hreg : (fderiv ℝ (dirichletInput G f) y).IsInvertible) {a u v : (C(I,E))}
    (hu : u=a+G (pathForceDerivative f hf y u)) (hv : v=a+G (pathForceDerivative f hf y v)) : u=v := by
  obtain ⟨e,he⟩ := hreg
  apply e.injective
  change (e : (C(I,E)) →L[ℝ] (C(I,E))) u=(e : (C(I,E)) →L[ℝ] (C(I,E))) v
  rw [he,dirichletInput_derivative G f hf,sub_apply,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact (sub_eq_iff_eq_add.mpr hu).trans (sub_eq_iff_eq_add.mpr hv).symm

theorem hasDerivAt_pathForceDerivative_apply (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F))
    {y v : ℝ → (C(I,E))} {y' v' : (C(I,E))} {t : ℝ} (dy : HasDerivAt y y' t) (dv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ pathForceDerivative f hf (y s) (v s))
      (pathApply (pathForceDerivative (⟨fderiv ℝ (f : E → F),hf.continuous_fderiv (by decide)⟩ : C(E,E →L[ℝ] F))
        (hf.fderiv_right (by simp)) (y t) y') (v t)+pathForceDerivative f hf (y t) v') t := by
  let D : C(E,E →L[ℝ] F) := ⟨fderiv ℝ (f : E → F),hf.continuous_fderiv (by decide)⟩
  have hD : ContDiff ℝ ∞ (D : E → E →L[ℝ] F) := hf.fderiv_right (by simp)
  have h₁ := (hasFDerivAt_pathForce D hD (y t)).comp_hasDerivAt t dy
  let A : C(I,E →L[ℝ] F) →L[ℝ] ((C(I,E)) →L[ℝ] (C(I,F))) := pathApply
  have h₂ : HasDerivAt (fun s ↦ A (D.comp (y s))) (A (pathForceDerivative D hD (y t) y')) t :=
    A.hasFDerivAt.comp_hasDerivAt t h₁
  exact h₂.clm_apply dv

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.SmoothEndpointFamily
variable {d : ℕ} {C : Space d → Cubic d} {σ r : ℝ} {p : Space d} (F : SmoothEndpointFamily C σ p r)

def variation (q u : ((Space d) × (Space d))) : (PhaseCurve d) := fderiv ℝ F.phase q u
def mixedVariation (q u v : ((Space d) × (Space d))) : (PhaseCurve d) := fderiv ℝ (fun a ↦ F.variation a u) q v

def linearForce (q : ((Space d) × (Space d))) : (PhaseCurve d) →L[ℝ] (AccelerationCurve d) := pathForceDerivative F.force F.smoothForce (F.phase q)

def secondForce (q : ((Space d) × (Space d))) (u v : (PhaseCurve d)) : (AccelerationCurve d) :=
  let D : C(((Space d) × (Space d)),((Space d) × (Space d)) →L[ℝ] (Space d)) := ⟨fderiv ℝ (F.force : ((Space d) × (Space d)) → (Space d)),F.smoothForce.continuous_fderiv (by decide)⟩
  pathApply (pathForceDerivative D (F.smoothForce.fderiv_right (by simp)) (F.phase q) v) u

theorem secondForce_apply (q : ((Space d) × (Space d))) (u v : (PhaseCurve d)) (s : UnitInterval) : F.secondForce q u v s=
    fderiv ℝ (fderiv ℝ (F.force : ((Space d) × (Space d)) → (Space d))) (F.phase q s) (v s) (u s) := rfl

theorem smooth_variation {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (u : ((Space d) × (Space d))) : ContDiffAt ℝ ∞ (fun x ↦ F.variation x u) q :=
  ((F.smooth.contDiffAt (F.isOpen.mem_nhds hq)).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem variation_equation {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (u : ((Space d) × (Space d))) :
    F.variation q u=affinePhaseMap u+greenOperator (F.linearForce q (F.variation q u)) := by
  have dy := ((F.smooth.contDiffAt (F.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have df := (hasFDerivAt_pathForce F.force F.smoothForce (F.phase q)).comp q dy
  have rhs := (affinePhaseMap (d := d)).hasFDerivAt (x := q) |>.fun_add (greenOperator.hasFDerivAt.comp q df)
  have hn : ∀ᶠ a in 𝓝 q, a ∈ F.domain := F.isOpen.mem_nhds hq
  have h := dy.unique (rhs.congr_of_eventuallyEq (hn.mono fun a ha ↦ F.equation a ha))
  exact congrArg (fun L : ((Space d) × (Space d)) →L[ℝ] (PhaseCurve d) ↦ L u) h

theorem variation_unique {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (u : ((Space d) × (Space d))) {z : (PhaseCurve d)}
    (hz : z=affinePhaseMap u+greenOperator (F.linearForce q z)) : z=F.variation q u :=
  linearized_green_unique greenOperator F.force F.smoothForce (F.regular q hq) hz (F.variation_equation hq u)

theorem mixed_variation_equation {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (u v : ((Space d) × (Space d))) :
    F.mixedVariation q u v=greenOperator (F.secondForce q (F.variation q u) (F.variation q v)+
      F.linearForce q (F.mixedVariation q u v)) := by
  let line := fun t : ℝ ↦ q+t • v
  have h₀ : line 0=q := by simp [line]
  have dl : HasDerivAt line v 0 := by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ F.domain := dl.continuousAt (h₀ ▸ F.isOpen.mem_nhds hq)
  have dy : HasDerivAt (F.phase ∘ line) (F.variation q v) 0 :=
    ((F.smooth.contDiffAt (F.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dl h₀.symm
  have dw : HasDerivAt ((fun a ↦ F.variation a u) ∘ line) (F.mixedVariation q u v) 0 :=
    ((F.smooth_variation hq u).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dl h₀.symm
  have ds := hasDerivAt_pathForceDerivative_apply F.force F.smoothForce dy dw
  have drhs := (greenOperator.hasFDerivAt.comp_hasDerivAt 0 ds).const_add (affinePhaseMap u)
  have h := dw.unique (drhs.congr_of_eventuallyEq (hn.mono fun _ ht ↦ F.variation_equation ht u))
  simpa only [Function.comp_apply,h₀,secondForce,linearForce] using h

end EuclideanMidpointRigidity.SmoothEndpointFamily

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def midpointEvaluation : (PhaseCurve d) →L[ℝ] (Space d) := (ContinuousLinearMap.fst ℝ (Space d) (Space d)).comp (ContinuousMap.evalCLM ℝ middleParameter)

namespace OrientedEndpointChart
variable {C : Space d → Cubic d} {p : Space d} (D : OrientedEndpointChart C p)

theorem variation_law {q : ((Space d) × (Space d))} (hq : q ∈ D.domain) (u : ((Space d) × (Space d))) :
    midpointEvaluation (D.plus.variation q u)+midpointEvaluation (D.minus.variation q.swap u.swap)=u.1+u.2 := by
  let S : ((Space d) × (Space d)) →L[ℝ] ((Space d) × (Space d)) := (ContinuousLinearMap.snd ℝ (Space d) (Space d)).prod (ContinuousLinearMap.fst ℝ (Space d) (Space d))
  let L : ((Space d) × (Space d)) →L[ℝ] (Space d) := ContinuousLinearMap.fst ℝ (Space d) (Space d)+ContinuousLinearMap.snd ℝ (Space d) (Space d)
  have df := ((D.plus.smooth.contDiffAt (D.plus.isOpen.mem_nhds (D.plusDomain _ hq))).differentiableAt (by simp)).hasFDerivAt
  have dg := ((D.minus.smooth.contDiffAt (D.minus.isOpen.mem_nhds (D.minusDomain _ hq))).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (midpointEvaluation (d := d)).hasFDerivAt.comp q df
  have h₂ := (midpointEvaluation (d := d)).hasFDerivAt.comp q ((dg.comp q S.hasFDerivAt))
  have he : ∀ᶠ a in 𝓝 q, L a=midpointEvaluation (D.plus.phase a)+midpointEvaluation (D.minus.phase (S a)) :=
    (show ∀ᶠ a in 𝓝 q, a ∈ D.domain from D.isOpen.mem_nhds hq).mono fun a ha ↦ (D.law a ha).symm
  have h := (h₁.fun_add h₂).congr_of_eventuallyEq he
  exact congrArg (fun A : ((Space d) × (Space d)) →L[ℝ] (Space d) ↦ A u) (h.unique L.hasFDerivAt)

theorem mixed_variation_law {q : ((Space d) × (Space d))} (hq : q ∈ D.domain) (u v : ((Space d) × (Space d))) :
    midpointEvaluation (D.plus.mixedVariation q u v)+midpointEvaluation (D.minus.mixedVariation q.swap u.swap v.swap)=0 := by
  let S : ((Space d) × (Space d)) →L[ℝ] ((Space d) × (Space d)) := (ContinuousLinearMap.snd ℝ (Space d) (Space d)).prod (ContinuousLinearMap.fst ℝ (Space d) (Space d))
  have df := ((D.plus.smooth_variation (D.plusDomain q hq) u).differentiableAt (by simp)).hasFDerivAt
  have dg := ((D.minus.smooth_variation (D.minusDomain q hq) u.swap).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (midpointEvaluation (d := d)).hasFDerivAt.comp q df
  have h₂ := (midpointEvaluation (d := d)).hasFDerivAt.comp q (dg.comp q S.hasFDerivAt)
  have he : ∀ᶠ a in 𝓝 q, (fun _ : ((Space d) × (Space d)) ↦ u.1+u.2) a=
      midpointEvaluation (D.plus.variation a u)+midpointEvaluation (D.minus.variation (S a) u.swap) :=
    (show ∀ᶠ a in 𝓝 q, a ∈ D.domain from D.isOpen.mem_nhds hq).mono fun a ha ↦ (D.variation_law ha u).symm
  have h := (h₁.fun_add h₂).congr_of_eventuallyEq he
  exact congrArg (fun A : ((Space d) × (Space d)) →L[ℝ] (Space d) ↦ A v) (h.unique (hasFDerivAt_const _ _))

end OrientedEndpointChart
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def firstForceJet (C : (Space d) → Cubic d) (σ : ℝ) (z u : ((Space d) × (Space d))) : (Space d) :=
  -σ • (firstProduct C z.1 u.1 z.2 z.2+(2:ℝ) • K (C z.1) z.2 u.2)

def secondForceJet (C : (Space d) → Cubic d) (σ : ℝ) (z v u : ((Space d) × (Space d))) : (Space d) :=
  -σ • (secondProduct C z.1 v.1 u.1 z.2 z.2+
    (2:ℝ) • firstProduct C z.1 u.1 z.2 v.2+
    (2:ℝ) • firstProduct C z.1 v.1 z.2 u.2+
    (2:ℝ) • K (C z.1) v.2 u.2)

theorem contDiffAt_geodesicForce {C : (Space d) → Cubic d} {z : ((Space d) × (Space d))} (hC : ContDiffAt ℝ ∞ C z.1) (σ : ℝ) :
    ContDiffAt ℝ ∞ (geodesicForce C σ) z := by
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hi := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := Cubic d) (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have h : ContDiffAt ℝ ∞ (fun q : ((Space d) × (Space d)) ↦ inc (C q.1)) z := (hi.contDiffAt.comp z.1 hC).comp z contDiffAt_fst
  exact ((h.clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).const_smul (-σ)

theorem fderiv_geodesicForce_apply {C : (Space d) → Cubic d} (σ : ℝ) (z u : ((Space d) × (Space d))) (hC : ContDiffAt ℝ ∞ C z.1) :
    fderiv ℝ (geodesicForce C σ) z u=firstForceJet C σ z u := by
  let x := fun t : ℝ ↦ z.1+t • u.1
  let v := fun t : ℝ ↦ z.2+t • u.2
  let line := fun t ↦ (x t,v t)
  have hx : HasDerivAt x u.1 0 := by simpa [x] using ((hasDerivAt_id (0:ℝ)).smul_const u.1).const_add z.1
  have hv : HasDerivAt v u.2 0 := by simpa [v] using ((hasDerivAt_id (0:ℝ)).smul_const u.2).const_add z.2
  have hl : HasDerivAt line u 0 := hx.prodMk hv
  have h₀ : line 0=z := by simp [line,x,v]
  have hx₀ : x 0=z.1 := by simp [x]
  have hv₀ : v 0=z.2 := by simp [v]
  have dc := (hC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx hx₀.symm
  have df := ((contDiffAt_geodesicForce hC σ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h₀.symm
  have h := df.unique ((hasDerivAt_K dc hv hv).fun_const_smul (-σ))
  simp only [Function.comp_apply,hx₀,hv₀,K_symm (C z.1) u.2 z.2] at h
  rw [h]
  unfold firstForceJet firstProduct
  module

theorem fderiv_geodesicForce_second {Ω : Set (Space d)} (hΩ : IsOpen Ω) {C : (Space d) → Cubic d}
    (hC : ContDiffOn ℝ ∞ C Ω) (σ : ℝ) (z v u : ((Space d) × (Space d))) (hz : z.1 ∈ Ω) :
    fderiv ℝ (fderiv ℝ (geodesicForce C σ)) z v u=secondForceJet C σ z v u := by
  let x := fun t : ℝ ↦ z.1+t • v.1
  let w := fun t : ℝ ↦ z.2+t • v.2
  let line := fun t ↦ (x t,w t)
  have hx : HasDerivAt x v.1 0 := by simpa [x] using ((hasDerivAt_id (0:ℝ)).smul_const v.1).const_add z.1
  have hw : HasDerivAt w v.2 0 := by simpa [w] using ((hasDerivAt_id (0:ℝ)).smul_const v.2).const_add z.2
  have hl : HasDerivAt line v 0 := hx.prodMk hw
  have h₀ : line 0=z := by simp [line,x,w]
  have hx₀ : x 0=z.1 := by simp [x]
  have hw₀ : w 0=z.2 := by simp [w]
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), x t ∈ Ω := hx.continuousAt (hx₀ ▸ hΩ.mem_nhds hz)
  have hc := hC.contDiffAt (hΩ.mem_nhds hz)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ (geodesicForce C σ)) z := (contDiffAt_geodesicForce hc σ).fderiv_right (by first | assumption | (rw [← WithTop.coe_one (α := ℕ∞)]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 4]; exact WithTop.coe_le_coe.mpr le_top) | (rw [← WithTop.coe_ofNat (α := ℕ∞) 6]; exact WithTop.coe_le_coe.mpr le_top) | simp)
  have dD := (hD.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h₀.symm
  have lhs := dD.clm_apply (hasDerivAt_const (0:ℝ) u)
  have dc := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx hx₀.symm
  have d₁ := hasDerivAt_firstProduct C (hx₀ ▸ hc) hx (hasDerivAt_const (0:ℝ) u.1) hw hw
  have d₂ := hasDerivAt_K dc hw (hasDerivAt_const (0:ℝ) u.2)
  have rhs := (d₁.fun_add (d₂.fun_const_smul (2:ℝ))).fun_const_smul (-σ)
  have h := lhs.unique (rhs.congr_of_eventuallyEq (hn.mono fun t ht ↦ fderiv_geodesicForce_apply σ (line t) u (hC.contDiffAt (hΩ.mem_nhds ht))))
  simp only [Function.comp_apply,hx₀,hw₀,map_zero,add_zero] at h
  have hj₀ : firstProduct C z.1 0 z.2 z.2=0 := by simp [firstProduct,K]
  have hk₀ : K (C z.1) z.2 0=0 := by simp [K]
  rw [h,secondForceJet,hj₀,hk₀]
  simp only [firstProduct,add_zero,K_symm (fderiv ℝ C z.1 u.1) v.2 z.2]
  module

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem green_phase_eq {y : (PhaseCurve d)} {a : (AccelerationCurve d)} {L R : (Space d)} (hy : y=affinePhase L R+greenOperator a) (t : UnitInterval) :
    (bvpPosition L R a t,bvpVelocity L R a t)=y t := by
  simpa only [bvpPosition,bvpVelocity,ContinuousMap.add_apply,affinePhase,ContinuousMap.coe_mk,
    Prod.mk_add_mk,greenOperator_apply] using (congrArg (fun z : (PhaseCurve d) ↦ z t) hy).symm

theorem green_phase_of_derivatives {y : (PhaseCurve d)} {a : (AccelerationCurve d)} {L R : (Space d)} {x v : ℝ → (Space d)}
    (hphase : ∀ t : UnitInterval, y t=(x t,v t))
    (hx : ∀ t ∈ UnitInterval, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ UnitInterval, HasDerivAt v (pathExtend a t) t) (h₀ : x 0=L) (h₁ : x 1=R) :
    y=affinePhase L R+greenOperator a := by
  let X := fun t ↦ x t-bvpPosition L R a t
  let V := fun t ↦ v t-bvpVelocity L R a t
  have dX (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt X (V t) t :=
    (hx t ht).fun_sub (hasDerivAt_bvpPosition L R a t)
  have dV (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt V 0 t := by
    simpa only [V,sub_self] using (hv t ht).fun_sub (hasDerivAt_bvpVelocity L R a t)
  have hX₀ : X 0=0 := by simp [X,h₀]
  have hX₁ : X 1=0 := by simp [X,h₁]
  ext t : 1
  rw [hphase]
  apply Prod.ext
  · change x t=bvpPosition L R a t
    exact sub_eq_zero.mp (dirichlet_unique X V dX dV hX₀ hX₁ t t.property)
  · change v t=bvpVelocity L R a t
    have hb := dirichlet_velocity_bound X V (fun _ ↦ 0) 0 dX dV (by simp) hX₀ hX₁ t t.property
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

structure ChordProfile (κ : ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  first : ∀ s, HasDerivAt value (slope s) s
  second : ∀ s, HasDerivAt slope (κ*slope s) s

def tiltFactor (κ h : ℝ) := if κ=0 then (2*h)⁻¹ else κ/(Real.exp (κ*h)-Real.exp (-κ*h))
def tiltValue (κ h s : ℝ) := if κ=0 then (s+h)/(2*h) else
  (Real.exp (κ*s)-Real.exp (-κ*h))/(Real.exp (κ*h)-Real.exp (-κ*h))

def rightTilt (κ h : ℝ) : ChordProfile κ where
  value := tiltValue κ h
  slope := fun s ↦ tiltFactor κ h*Real.exp (κ*s)
  first s := by
    by_cases hκ : κ=0
    · subst κ
      rw [show tiltValue 0 h=fun s ↦ (s+h)/(2*h) by funext s; simp [tiltValue]]
      simp only [tiltFactor,ite_true,zero_mul,Real.exp_zero,mul_one]
      simpa only [id_eq,one_div] using ((hasDerivAt_id s).add_const h).div_const (2*h)
    · have he := (Real.hasDerivAt_exp (κ*s)).comp s ((hasDerivAt_id s).const_mul κ)
      have hd := (he.sub_const (Real.exp (-κ*h))).div_const (Real.exp (κ*h)-Real.exp (-κ*h))
      rw [show tiltValue κ h=fun s ↦ (Real.exp (κ*s)-Real.exp (-κ*h))/(Real.exp (κ*h)-Real.exp (-κ*h)) by funext s; simp [tiltValue,hκ]]
      simp only [tiltFactor,if_neg hκ]
      convert hd using 1 <;> first | rfl | ring
  second s := by
    have he := (Real.hasDerivAt_exp (κ*s)).comp s ((hasDerivAt_id s).const_mul κ)
    convert he.const_mul (tiltFactor κ h) using 1 <;> first | rfl | ring

def ChordProfile.complement {κ : ℝ} (J : ChordProfile κ) : ChordProfile κ where
  value := fun s ↦ 1-J.value s
  slope := fun s ↦ -J.slope s
  first s := (J.first s).const_sub 1
  second s := by simpa only [mul_neg] using (J.second s).fun_neg

theorem tiltFactor_ne_zero {κ h : ℝ} (hh : 0< h) : tiltFactor κ h≠0 := by
  by_cases hκ : κ=0
  · simp [tiltFactor,hκ,hh.ne']
  · have hne : Real.exp (κ*h)≠Real.exp (-κ*h) := by
      intro he
      have heq := Real.exp_injective he
      exact mul_ne_zero hκ hh.ne' (by linarith : κ*h=0)
    exact by simpa only [tiltFactor,if_neg hκ] using div_ne_zero hκ (sub_ne_zero.mpr hne)

@[simp] theorem tiltValue_left (κ h : ℝ) : tiltValue κ h (-h)=0 := by
  by_cases hκ : κ=0 <;> simp [tiltValue,hκ]

@[simp] theorem tiltValue_right (κ : ℝ) {h : ℝ} (hh : 0< h) : tiltValue κ h h=1 := by
  by_cases hκ : κ=0
  · rw [tiltValue,if_pos hκ,← two_mul,div_self (mul_ne_zero (by norm_num) hh.ne')]
  · have hfac := tiltFactor_ne_zero (κ := κ) hh
    rw [tiltFactor,if_neg hκ] at hfac
    have hden : Real.exp (κ*h)-Real.exp (-κ*h)≠0 := fun hz ↦ hfac (by rw [hz,div_zero])
    simpa only [tiltValue,if_neg hκ] using div_self hden

theorem ChordProfile.time_derivatives {κ h : ℝ} (J : ChordProfile κ) (hh : 0≤ h) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s ↦ J.value (chordParameter h s)) (chordSpeed h t*J.slope (chordParameter h t)) t ∧
    HasDerivAt (fun s ↦ chordSpeed h s*J.slope (chordParameter h s))
      ((κ-1)*(chordSpeed h t)^2*J.slope (chordParameter h t)) t := by
  have hd := hasDerivAt_chordParameter hh ht
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def,mul_comm] using (J.first _).comp t hd
  · have h₂ := (hasDerivAt_chordSpeed hh ht).fun_mul ((J.second _).comp t hd)
    simp only [Function.comp_apply] at h₂
    convert h₂ using 1 <;> first | rfl | ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

def chordEnds (p u : (Space d)) (h : ℝ) : ((Space d) × (Space d)) := (p+(-h) • u,p+h • u)

structure RealizedChord (Ω : Set (Space d)) (C : (Space d) → Cubic d) (σ : ℝ) (p u : (Space d)) (h : ℝ) (B : ((Space d) →L[ℝ] (Space d))) {r : ℝ}
    (F : SmoothEndpointFamily C σ p r) : Prop extends AxialChord Ω C σ p u h B where
  mem : chordEnds p u h ∈ F.domain
  path_eq : ∀ t : UnitInterval, F.phase (chordEnds p u h) t=(axialPosition p u h t,axialVelocity u h t)

namespace RealizedChord
variable {Ω : Set (Space d)} {C : Space d → Cubic d} {σ r : ℝ} {p u : Space d} {h : ℝ} {B : Space d →L[ℝ] Space d}
  {F : SmoothEndpointFamily C σ p r} (J : RealizedChord Ω C σ p u h B F)
include J

theorem force_on_chord (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (Y : (PhaseCurve d)) (t : UnitInterval) :
    F.linearForce (chordEnds p u h) Y t=(-(2*chordSpeed h t)) • B (Y t).2 := by
  let z := p+chordParameter h t • u
  have hs := chordParameter_bounds J.positive.le t.property
  have hc : ContDiffAt ℝ ∞ C z := hC.contDiffAt (hΩ.mem_nhds (J.inside _ hs))
  change fderiv ℝ (F.force : ((Space d) × (Space d)) → (Space d)) (F.phase (chordEnds p u h) t) (Y t)=_
  rw [(F.forceGerm _ J.mem t).fderiv_eq,J.path_eq t,fderiv_geodesicForce_apply σ _ _ hc]
  have h₀ : K (fderiv ℝ C z (Y t).1) u u=0 := J.stationary _ hs _
  have hB : σ • K (C z) u (Y t).2=B (Y t).2 := J.slice _ hs _
  change -σ • (K (fderiv ℝ C z (Y t).1) (chordSpeed h t • u) (chordSpeed h t • u)+
    (2:ℝ) • K (C z) (chordSpeed h t • u) (Y t).2)=_
  simp only [K_smul_left,K_smul_right,h₀,smul_zero,zero_add,← hB]
  module

theorem translation (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (l : (Space d)) :
    F.variation (chordEnds p u h) (l,l)=ContinuousMap.const UnitInterval (l,(0:(Space d))) := by
  let y : (PhaseCurve d) := ContinuousMap.const UnitInterval (l,0)
  apply Eq.symm
  apply F.variation_unique J.mem
  have hz : F.linearForce (chordEnds p u h) y=0 := by
    ext t : 1
    rw [J.force_on_chord hΩ hC]; simp [y]
  change y=affinePhaseMap (l,l)+greenOperator (F.linearForce _ y)
  rw [hz,map_zero,add_zero,affinePhaseMap_apply,affinePhase_diagonal]

theorem profile (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (w : (Space d)) {b : ℝ} (heig : B w=b • w)
    (T : ChordProfile (1-2*b)) (t : UnitInterval) :
    F.variation (chordEnds p u h) (T.value (-h) • w,T.value h • w) t =
      (T.value (chordParameter h t) • w,(chordSpeed h t*T.slope (chordParameter h t)) • w) := by
  let x := fun s ↦ T.value (chordParameter h s) • w
  let v := fun s ↦ (chordSpeed h s*T.slope (chordParameter h s)) • w
  let a := fun s ↦ (((1-2*b)-1)*(chordSpeed h s)^2*T.slope (chordParameter h s)) • w
  have dx (s : ℝ) (hs : s ∈ UnitInterval) : HasDerivAt x (v s) s :=
    ((T.time_derivatives J.positive.le hs).1).smul_const w
  have dv (s : ℝ) (hs : s ∈ UnitInterval) : HasDerivAt v (a s) s :=
    ((T.time_derivatives J.positive.le hs).2).smul_const w
  let Y : (PhaseCurve d) := ⟨fun s ↦ (x s,v s),
    (continuousOn_iff_continuous_domRestrict.mp (HasDerivAt.continuousOn dx)).prodMk
      (continuousOn_iff_continuous_domRestrict.mp (HasDerivAt.continuousOn dv))⟩
  let A := F.linearForce (chordEnds p u h) Y
  have ha (s : ℝ) (hs : s ∈ UnitInterval) : pathExtend A s=a s := by
    rw [pathExtend_mem A s hs]
    change F.linearForce (chordEnds p u h) Y ⟨s,hs⟩=a s
    rw [J.force_on_chord hΩ hC]
    change (-(2*chordSpeed h s)) • B ((chordSpeed h s*T.slope (chordParameter h s)) • w)=a s
    rw [map_smul,heig]
    dsimp only [a]
    module
  have hY := green_phase_of_derivatives (a := A) (y := Y) (x := x) (v := v) (fun _ ↦ rfl)
    dx (fun s hs ↦ ha s hs ▸ dv s hs) (show x 0=T.value (-h) • w by simp [x]) (show x 1=T.value h • w by simp [x])
  have hy := F.variation_unique J.mem (T.value (-h) • w,T.value h • w) hY
  exact congrArg (fun y : (PhaseCurve d) ↦ y t) hy.symm

set_option synthInstance.maxHeartbeats 110000 in
set_option maxHeartbeats 1000000 in
theorem second_force_on_chord (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (l w : (Space d)) {b : ℝ}
    (heig : B w=b • w) (T : ChordProfile (1-2*b)) (t : UnitInterval) :
    let q := chordEnds p u h
    let s := chordParameter h t
    let v := chordSpeed h t
    let z := p+s • u
    F.secondForce q (F.variation q (l,l)) (F.variation q (T.value (-h) • w,T.value h • w)) t=
      -σ • ((v^2*T.value s) • secondProduct C z w l u u+
        (2*v^2*T.slope s) • firstProduct C z l u w) := by
  dsimp only
  rw [F.secondForce_apply,J.translation hΩ hC,J.profile hΩ hC w heig T]
  have hs := chordParameter_bounds J.positive.le t.property
  have hg := F.forceGerm _ J.mem t
  rw [(hg.fderiv (𝕜 := ℝ)).fderiv_eq,J.path_eq t,fderiv_geodesicForce_second hΩ hC σ _ _ _ (J.inside _ hs)]
  let z := p+chordParameter h t • u
  have hz₁ : ∀ m n, K (fderiv ℝ C z m) n 0=0 := by simp [K]
  have hz₂ : ∀ n, K (C z) n 0=0 := by simp [K]
  change secondForceJet C σ (z,chordSpeed h t • u)
    (T.value (chordParameter h t) • w,(chordSpeed h t*T.slope (chordParameter h t)) • w) (l,0)=_
  simp only [secondForceJet,secondProduct,firstProduct,Prod.fst,Prod.snd,K_smul_left,K_smul_right,
    map_smul,smul_apply,K_smul_coeff,hz₁,hz₂,smul_zero,add_zero]
  module

end RealizedChord
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

def chordTime (h s : ℝ) := (Real.exp s-Real.exp (-h))/(Real.exp h-Real.exp (-h))
def chordTimeSpeed (h s : ℝ) := Real.exp s/(Real.exp h-Real.exp (-h))

theorem chordDifference_pos {h : ℝ} (hh : 0< h) : 0< Real.exp h-Real.exp (-h) :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem chordTime_mem {s h : ℝ} (hh : 0< h) (hs : s ∈ Icc (-h) h) : chordTime h s ∈ Icc (0:ℝ) 1 := by
  have hd := chordDifference_pos hh
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hs.1)) hd.le,?_⟩
  exact (div_le_one hd).mpr (sub_le_sub_right (Real.exp_le_exp.mpr hs.2) _)

@[simp] theorem chordTime_left (h : ℝ) : chordTime h (-h)=0 := by simp [chordTime]
@[simp] theorem chordTime_right {h : ℝ} (hh : 0< h) : chordTime h h=1 := div_self (chordDifference_pos hh).ne'

theorem hasDerivAt_chordTime (h s : ℝ) : HasDerivAt (chordTime h) (chordTimeSpeed h s) s :=
  ((Real.hasDerivAt_exp s).sub_const (Real.exp (-h))).div_const _
theorem hasDerivAt_chordTimeSpeed (h s : ℝ) : HasDerivAt (chordTimeSpeed h) (chordTimeSpeed h s) s :=
  (Real.hasDerivAt_exp s).div_const _

theorem chordDensity_at_time {h : ℝ} (hh : 0< h) (s : ℝ) : chordDensity h (chordTime h s)=Real.exp s := by
  unfold chordDensity chordTime
  rw [div_mul_cancel₀ _ (chordDifference_pos hh).ne']
  ring

theorem chordParameter_at_time {h : ℝ} (hh : 0< h) (s : ℝ) : chordParameter h (chordTime h s)=s := by
  rw [chordParameter,chordDensity_at_time hh,Real.log_exp]

theorem chordSpeed_timeSpeed {h : ℝ} (hh : 0< h) (s : ℝ) :
    chordSpeed h (chordTime h s)*chordTimeSpeed h s=1 := by
  rw [chordSpeed,chordTimeSpeed,chordDensity_at_time hh]
  field_simp [(chordDifference_pos hh).ne',(Real.exp_pos s).ne']

theorem chordTime_midpoint {h : ℝ} (hh : 0< h) : chordTime h (Real.log (Real.cosh h))=1/2 := by
  rw [chordTime,Real.exp_log (Real.cosh_pos _),Real.cosh_eq]
  field_simp [(chordDifference_pos hh).ne']
  ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section

namespace EuclideanMidpointRigidity.Endpoint
open Polynomial

def v₁ (f₁ : ℝ) : ℝ[X] := C (f₁/6) * (X^3-X)

def v₂ (η f₁ f₂ : ℝ) : ℝ[X] :=
  C (η*f₁/24 + f₂/12) * (X^4-1) - C (η*f₁/12) * (X^2-1)

def v₃ (η f₁ f₂ f₃ : ℝ) : ℝ[X] :=
  C (η^2*f₁/120 + η*f₂/60 + f₃/20) * (X^5-X) -
    C (η^2*f₁/36) * (X^3-X)

def v₄ (η f₁ f₂ f₃ f₄ : ℝ) : ℝ[X] :=
  C (η^3*f₁/720 + η^2*f₂/360 + η*f₃/120 + f₄/30) * (X^6-1) -
    C (η^3*f₁/144) * (X^4-1) +
    C (7*η^3*f₁/720 - η^2*f₂/120 - η*f₃/40) * (X^2-1)

theorem coefficient_equations (η f₁ f₂ f₃ f₄ : ℝ) :
    (v₁ f₁).derivative.derivative = C f₁ * X ∧
    (v₂ η f₁ f₂).derivative.derivative = C η * (v₁ f₁).derivative + C f₂ * X^2 ∧
    (v₃ η f₁ f₂ f₃).derivative.derivative =
      C η * (v₂ η f₁ f₂).derivative + C f₃ * X^3 ∧
    (v₄ η f₁ f₂ f₃ f₄).derivative.derivative =
      C η * (v₃ η f₁ f₂ f₃).derivative + C f₄ * X^4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext n <;>
    simp only [coeff_derivative, v₁, v₂, v₃, v₄, coeff_add, coeff_sub, coeff_C_mul,
      coeff_X_pow, coeff_X, coeff_one] <;>
    (by_cases h : n < 6
     · interval_cases n <;> norm_num <;> ring
     · split_ifs <;> first | omega | simp_all)

theorem coefficient_endpoints (η f₁ f₂ f₃ f₄ x : ℝ) (hx : x = -1 ∨ x = 1) :
    (v₁ f₁).eval x = 0 ∧ (v₂ η f₁ f₂).eval x = 0 ∧
    (v₃ η f₁ f₂ f₃).eval x = 0 ∧ (v₄ η f₁ f₂ f₃ f₄).eval x = 0 := by
  rcases hx with rfl | rfl <;> norm_num [v₁, v₂, v₃, v₄]

def fourth (η f₁ f₂ : ℝ) : ℝ :=
  (v₁ f₁).coeff 1 / 2 + (v₂ η f₁ f₂).coeff 0

def sixth (η f₁ f₂ f₃ f₄ : ℝ) : ℝ :=
  -(v₁ f₁).coeff 1 / 12 + (v₁ f₁).coeff 3 / 8 +
    (v₂ η f₁ f₂).coeff 2 / 4 + (v₃ η f₁ f₂ f₃).coeff 1 / 2 +
    (v₄ η f₁ f₂ f₃ f₄).coeff 0

theorem fourth_eq (η f₁ f₂ : ℝ) :
    fourth η f₁ f₂ = (f₁*(η-2) - 2*f₂)/24 := by
  norm_num [fourth, v₁, v₂, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  ring

theorem sixth_eq (η f₁ f₂ f₃ f₄ : ℝ) :
    sixth η f₁ f₂ f₃ f₄ =
      ((-3*η^3+7*η^2-15*η+25)*f₁ + (4*η^2-6*η)*f₂ +
        (12*η-18)*f₃ - 24*f₄)/720 := by
  simp only [sixth, v₁, v₂, v₃, v₄, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num
  ring

end EuclideanMidpointRigidity.Endpoint
end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

structure ScalarDirichlet (η h : ℝ) (f x v : ℝ → ℝ) : Prop where
  position : ∀ s ∈ Icc (-h) h, HasDerivAt x (v s) s
  velocity : ∀ s ∈ Icc (-h) h, HasDerivAt v (η*v s+f s) s
  left : x (-h)=0
  right : x h=0

theorem ScalarDirichlet.add {η h : ℝ} {f g x y v w : ℝ → ℝ}
    (H : ScalarDirichlet η h f x v) (J : ScalarDirichlet η h g y w) :
    ScalarDirichlet η h (fun s ↦ f s+g s) (fun s ↦ x s+y s) (fun s ↦ v s+w s) where
  position s hs := (H.position s hs).fun_add (J.position s hs)
  velocity s hs := by
    apply ((H.velocity s hs).fun_add (J.velocity s hs)).congr_deriv
    ring
  left := by simp [H.left,J.left]
  right := by simp [H.right,J.right]

def VanishingResponse (η h : ℝ) (f : ℝ → ℝ) : Prop := ∃ x v, ScalarDirichlet η h f x v ∧ x (Real.log (Real.cosh h))=0

theorem scalar_response_in_line_coordinate {h b : ℝ} (hh : 0< h) {f x v : ℝ → ℝ}
    (dx : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt x (v t) t)
    (dv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt v
      ((chordSpeed h t)^2*f (chordParameter h t)-2*b*chordSpeed h t*v t) t)
    (h₀ : x 0=0) (h₁ : x 1=0) :
    ∃ X V, ScalarDirichlet (1-2*b) h f X V ∧ X (Real.log (Real.cosh h))=x (1/2) := by
  let X := x ∘ chordTime h
  let V := fun s ↦ chordTimeSpeed h s*v (chordTime h s)
  refine ⟨X,V,⟨?_,?_,?_,?_⟩,?_⟩
  · intro s hs
    simpa only [X,V,mul_comm] using (dx _ (chordTime_mem hh hs)).comp s (hasDerivAt_chordTime h s)
  · intro s hs
    let c := chordSpeed h (chordTime h s)
    let d := chordTimeSpeed h s
    let g := v (chordTime h s)
    have hcd : c*d=1 := chordSpeed_timeSpeed hh s
    have h := (hasDerivAt_chordTimeSpeed h s).fun_mul ((dv _ (chordTime_mem hh hs)).comp s (hasDerivAt_chordTime h s))
    rw [chordParameter_at_time hh] at h
    change HasDerivAt V (d*g+d*((c^2*f s-2*b*c*g)*d)) s at h
    have he : d*g+d*((c^2*f s-2*b*c*g)*d)=(1-2*b)*V s+f s := by
      change _=(1-2*b)*(d*g)+f s
      calc
        _ = (1-2*b*(c*d))*(d*g)+(c*d)^2*f s := by ring
        _ = _ := by rw [hcd]; ring
    rwa [he] at h
  · simpa only [X,Function.comp_apply,chordTime_left] using h₀
  · simpa only [X,Function.comp_apply,chordTime_right hh] using h₁
  · exact congrArg x (chordTime_midpoint hh)

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

def translationSource (C : (Space d) → Cubic d) (p u l w o : (Space d)) (s : ℝ) :=
  ⟪o,secondProduct C (p+s • u) w l u u⟫_ℝ
def tiltSource (C : (Space d) → Cubic d) (p u l w o : (Space d)) (s : ℝ) :=
  ⟪o,firstProduct C (p+s • u) l u w⟫_ℝ

namespace RealizedChord
variable {Ω : Set (Space d)} {C : Space d → Cubic d} {σ r : ℝ} {p u : Space d} {h : ℝ} {B : Space d →L[ℝ] Space d}
  {F : SmoothEndpointFamily C σ p r} (J : RealizedChord Ω C σ p u h B F)
include J

theorem symmetric_slice (o v : (Space d)) : ⟪o,B v⟫_ℝ =⟪B o,v⟫_ℝ := by
  have ht : 0 ∈ Icc (-h) h := ⟨neg_nonpos.mpr J.positive.le,J.positive.le⟩
  rw [← J.slice 0 ht v,← J.slice 0 ht o,real_inner_smul_right,real_inner_smul_left,K_selfAdjoint]

theorem projected_response (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (l w o : (Space d)) {b c : ℝ}
    (hw : B w=b • w) (ho : B o=c • o) (T : ChordProfile (1-2*b)) :
    let q := chordEnds p u h
    let f := fun s ↦ -σ*(T.value s*translationSource C p u l w o s + 2*T.slope s*tiltSource C p u l w o s)
    ∃ X V, ScalarDirichlet (1-2*c) h f X V ∧
      X (Real.log (Real.cosh h))=⟪o,midpointEvaluation (F.mixedVariation q (l,l) (T.value (-h) • w,T.value h • w))⟫_ℝ := by
  let q := chordEnds p u h
  let j : ((Space d) × (Space d)) := (T.value (-h) • w,T.value h • w)
  let Y := F.mixedVariation q (l,l) j
  let N := F.secondForce q (F.variation q (l,l)) (F.variation q j)
  let A := N+F.linearForce q Y
  let x := bvpPosition (0:(Space d)) 0 A
  let v := bvpVelocity (0:(Space d)) 0 A
  let f := fun s ↦ -σ*(T.value s*translationSource C p u l w o s+2*T.slope s*tiltSource C p u l w o s)
  have hy : Y=affinePhase 0 0+greenOperator A := by
    have hz : affinePhase (0:(Space d)) 0=0 := by ext t : 1; simp [affinePhase]
    rw [hz,zero_add]
    exact F.mixed_variation_equation J.mem (l,l) j
  have hpath (t : UnitInterval) : (x t,v t)=Y t := green_phase_eq hy t
  have hf (t : UnitInterval) :
      ⟪o,A t⟫_ℝ =(chordSpeed h t)^2*f (chordParameter h t)-2*c*chordSpeed h t*⟪o,v t⟫_ℝ := by
    let s := chordParameter h t
    let k := chordSpeed h t
    have hN : N t= -σ • ((k^2*T.value s) • secondProduct C (p+s • u) w l u u+
      (2*k^2*T.slope s) • firstProduct C (p+s • u) l u w) := J.second_force_on_chord hΩ hC l w hw T t
    have hL : F.linearForce q Y t=(-(2*k)) • B (v t) := by
      rw [J.force_on_chord hΩ hC,← hpath]
    change ⟪o,N t+F.linearForce q Y t⟫_ℝ =k^2*f s-2*c*k*⟪o,v t⟫_ℝ
    rw [hN,hL]
    simp only [f,translationSource,tiltSource,inner_add_right,real_inner_smul_right,J.symmetric_slice o (v t),ho,real_inner_smul_left]
    ring
  let «π» : (Space d) →L[ℝ] ℝ := innerSL ℝ o
  have dx (t : ℝ) (_ : t ∈ UnitInterval) : HasDerivAt (π ∘ x) (π (v t)) t := π.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bvpPosition _ _ _ t)
  have dv (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt (π ∘ v)
      ((chordSpeed h t)^2*f (chordParameter h t)-2*c*chordSpeed h t*π (v t)) t := by
    have hv := π.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bvpVelocity (0:(Space d)) 0 A t)
    rw [pathExtend_mem _ t ht] at hv
    exact hf ⟨t,ht⟩ ▸ hv
  obtain ⟨X,V,hsol,he⟩ := scalar_response_in_line_coordinate J.positive (v := π ∘ v) dx dv
    (show (π ∘ x) 0=0 by simp [x]) (show (π ∘ x) 1=0 by simp [x])
  refine ⟨X,V,hsol,he.trans ?_⟩
  exact congrArg (fun z : (Space d) × (Space d) ↦ π z.1) (hpath middleParameter)

end RealizedChord
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

theorem VanishingResponse.congr {η h : ℝ} {f g : ℝ → ℝ}
    (hf : VanishingResponse η h f) (he : EqOn f g (Icc (-h) h)) : VanishingResponse η h g := by
  obtain ⟨x,v,H,hm⟩ := hf
  exact ⟨x,v,⟨H.position,fun s hs ↦ he hs ▸ H.velocity s hs,H.left,H.right⟩,hm⟩

theorem VanishingResponse.add {η h : ℝ} {f g : ℝ → ℝ}
    (hf : VanishingResponse η h f) (hg : VanishingResponse η h g) : VanishingResponse η h (fun s ↦ f s+g s) := by
  obtain ⟨x,v,H,hm⟩ := hf
  obtain ⟨y,w,J,hn⟩ := hg
  exact ⟨_,_,H.add J,by simp only [hm,hn,add_zero]⟩

theorem VanishingResponse.smul {η h : ℝ} {f : ℝ → ℝ} (hf : VanishingResponse η h f) (r : ℝ) :
    VanishingResponse η h (fun s ↦ r*f s) := by
  obtain ⟨x,v,H,hm⟩ := hf
  refine ⟨fun s ↦ r*x s,fun s ↦ r*v s,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun s hs ↦ (H.position s hs).const_mul r
  · intro s hs
    apply ((H.velocity s hs).const_mul r).congr_deriv
    ring
  · simp only [H.left,mul_zero]
  · simp only [H.right,mul_zero]
  · simp only [hm,mul_zero]

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

def sourceTaylor (a b c d x : ℝ) := a*x+b*x^2+c*x^3+d*x^4

def HasFourCoefficients (f : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  ∃ ρ M : ℝ, 0<ρ ∧ 0≤ M ∧ ∀ x, |x|<ρ → |f x-sourceTaylor a b c d x|≤ M*|x|^5

theorem hasFourCoefficients_of_derivatives {W : Set ℝ} {f : ℝ → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hp : 0 ∈ W) {a b c d : ℝ} (h₀ : f 0=0) (h₁ : iteratedDeriv 1 f 0=a)
    (h₂ : iteratedDeriv 2 f 0=2*b) (h₃ : iteratedDeriv 3 f 0=6*c) (h₄ : iteratedDeriv 4 f 0=24*d) :
    HasFourCoefficients f a b c d := by
  obtain ⟨ρ,M,hρ,hM,hb⟩ := exists_spatialTaylor_bound hW hf hp 4
  refine ⟨ρ,M,hρ,hM,?_⟩
  intro x hx
  have ht : spatialTaylor f 4 0 x=sourceTaylor a b c d x := by
    simp only [spatialTaylor,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      iteratedDeriv_zero,h₀,h₁,h₂,h₃,h₄,smul_eq_mul,sourceTaylor]
    norm_num [Nat.factorial]
    ring
  simpa only [zero_add,Real.norm_eq_abs,ht] using hb x hx

theorem log_cosh_coefficients : HasFourCoefficients (fun x : ℝ ↦ Real.log (Real.cosh x)) 0 (1/2) 0 (-1/12) := by
  let m := fun x : ℝ ↦ Real.log (Real.cosh x)
  let T := Real.tanh
  have hm : ContDiff ℝ ∞ m := Real.contDiff_cosh.log (fun x ↦ (Real.cosh_pos x).ne')
  have d₁ (x : ℝ) : HasDerivAt m (T x) x := by
    simpa only [m,T,Real.tanh_eq_sinh_div_cosh] using (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  have d₂ (x : ℝ) : HasDerivAt T (1-(T x)^2) x := by
    have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    rw [show T=fun u ↦ Real.sinh u/Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
    apply h.congr_deriv
    field_simp [(Real.cosh_pos x).ne'] <;> ring
  have d₃ (x : ℝ) : HasDerivAt (fun u ↦ 1-(T u)^2) (-2*T x*(1-(T x)^2)) x := by
    convert ((d₂ x).fun_pow 2).const_sub 1 using 1 <;> first | rfl | ring
  have t₀ : T 0=0 := Real.tanh_zero
  have d₄ : HasDerivAt (fun u ↦ -2*T u*(1-(T u)^2)) (-2) 0 := by
    simpa only [t₀,zero_pow (by norm_num : 2≠0),sub_zero,mul_one,mul_zero,zero_mul,add_zero] using
      ((d₂ 0).const_mul (-2)).fun_mul (d₃ 0)
  have h₁ : iteratedDeriv 1 m=T := by rw [iteratedDeriv_one]; exact funext fun x ↦ (d₁ x).deriv
  have h₂ : iteratedDeriv 2 m=fun x ↦ 1-(T x)^2 := by rw [iteratedDeriv_succ,h₁]; exact funext fun x ↦ (d₂ x).deriv
  have h₃ : iteratedDeriv 3 m=fun x ↦ -2*T x*(1-(T x)^2) := by rw [iteratedDeriv_succ,h₂]; exact funext fun x ↦ (d₃ x).deriv
  apply hasFourCoefficients_of_derivatives isOpen_univ hm.contDiffOn (mem_univ 0)
  · simp [m]
  · rw [h₁,t₀]
  · norm_num [h₂,t₀]
  · norm_num [h₃,t₀]
  · change iteratedDeriv 4 m 0=_
    rw [iteratedDeriv_succ,h₃,d₄.deriv]
    norm_num

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Endpoint

def oddTilt (κ : ℝ) (f : ℝ → ℝ) (p s : ℝ) := Real.exp (κ*s)*(f (p+s)-f (p-s))

theorem oddTilt_coefficients {W : Set ℝ} {f : ℝ → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {p : ℝ} (hp : p ∈ W) (κ : ℝ) :
    let a := iteratedDeriv 1 f p
    let c := iteratedDeriv 3 f p
    HasFourCoefficients (oddTilt κ f p) (2*a) (2*κ*a) (κ^2*a+c/3) ((κ^3*a+κ*c)/3) := by
  let u := fun s : ℝ ↦ p+s
  let v := fun s : ℝ ↦ p-s
  let D := u ⁻¹' W ∩ v ⁻¹' W
  have hu : ContDiff ℝ ∞ u := contDiff_const.add contDiff_id
  have hv : ContDiff ℝ ∞ v := contDiff_const.sub contDiff_id
  have hD : IsOpen D := (hW.preimage hu.continuous).inter (hW.preimage hv.continuous)
  have h₀ : 0 ∈ D := by simp [D,u,v,hp]
  have h₁ : ContDiffOn ℝ ∞ (f ∘ u) D := hf.comp hu.contDiffOn (fun _ hx ↦ hx.1)
  have h₂ : ContDiffOn ℝ ∞ (f ∘ v) D := hf.comp hv.contDiffOn (fun _ hx ↦ hx.2)
  let F := (f ∘ u)-(f ∘ v)
  let G := fun s : ℝ ↦ Real.exp (κ*s)
  have hF : ContDiffOn ℝ ∞ F D := h₁.sub h₂
  have hG : ContDiff ℝ ∞ G := by dsimp [G]; fun_prop
  have hsol : ContDiffOn ℝ ∞ (oddTilt κ f p) D := hG.contDiffOn.mul hF
  have dF (n : ℕ) : iteratedDeriv n F 0=(1-(-1:ℝ)^n)*iteratedDeriv n f p := by
    rw [show F=(f ∘ u)-(f ∘ v) from rfl,iteratedDeriv_sub ((h₁.contDiffAt (hD.mem_nhds h₀)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))
      ((h₂.contDiffAt (hD.mem_nhds h₀)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))]
    change iteratedDeriv n (fun s ↦ f (p+s)) 0-iteratedDeriv n (fun s ↦ f (p-s)) 0=_
    simp only [iteratedDeriv_comp_const_add,iteratedDeriv_comp_const_sub,add_zero,sub_zero,smul_eq_mul]
    ring
  have dG (n : ℕ) : iteratedDeriv n G 0=κ^n := by simp [G,iteratedDeriv_exp_const_mul]
  have calcD (n : ℕ) : iteratedDeriv n (oddTilt κ f p) 0=
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*κ^i*((1-(-1:ℝ)^(n-i))*iteratedDeriv (n-i) f p) := by
    change iteratedDeriv n (G*F) 0=_
    rw [iteratedDeriv_mul (hG.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) ((hF.contDiffAt (hD.mem_nhds h₀)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))]
    simp only [dG,dF]
  apply hasFourCoefficients_of_derivatives hD hsol h₀
  · simp [oddTilt]
  all_goals rw [calcD] <;> norm_num [Finset.sum_range_succ,Nat.choose] <;> ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Endpoint

theorem smooth_line_derivative {W : Set ℝ} {f : ℝ → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (n : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv n f) W := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen hW (by simp)

theorem hasDerivAt_line_derivative {W : Set ℝ} {f : ℝ → ℝ} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {x : ℝ} (hx : x ∈ W) (n : ℕ) : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (((smooth_line_derivative hW hf n).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt

theorem exponential_form_of_third {W : Set ℝ} {f : ℝ → ℝ} {r p : ℝ} (hW : IsOpen W) (hc : IsPreconnected W)
    (hf : ContDiffOn ℝ ∞ f W) (hp : p ∈ W) (hr : r≠0) (hode : ∀ x ∈ W, iteratedDeriv 3 f x=r^2*iteratedDeriv 1 f x) :
    ∃ a b c : ℝ, ∀ x ∈ W, f x=a+b*Real.exp (r*x)+c*Real.exp (-(r*x)) := by
  let g := iteratedDeriv 1 f
  let k := iteratedDeriv 2 f
  let A := fun x ↦ r^2*f x-k x
  let B := fun x ↦ Real.exp (-(r*x))*(k x+r*g x)
  let C := fun x ↦ Real.exp (r*x)*(k x-r*g x)
  have constancy (F : ℝ → ℝ) (hF : ∀ x ∈ W, HasDerivAt F 0 x) : ∀ x ∈ W, F x=F p :=
    fun x hx ↦ hW.is_const_of_deriv_eq_zero hc (fun y hy ↦ (hF y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hF y hy).deriv) hx hp
  have d0 (x : ℝ) (hx : x ∈ W) : HasDerivAt f (g x) x := by simpa [g] using hasDerivAt_line_derivative hW hf hx 0
  have d1 (x : ℝ) (hx : x ∈ W) : HasDerivAt g (k x) x := hasDerivAt_line_derivative hW hf hx 1
  have d2 (x : ℝ) (hx : x ∈ W) : HasDerivAt k (r^2*g x) x := (hode x hx) ▸ hasDerivAt_line_derivative hW hf hx 2
  have dplus (x : ℝ) : HasDerivAt (fun s ↦ Real.exp (r*s)) (Real.exp (r*x)*r) x := by
    simpa only [Function.comp_def,id_eq,mul_one] using (Real.hasDerivAt_exp (r*x)).comp x ((hasDerivAt_id x).const_mul r)
  have dminus (x : ℝ) : HasDerivAt (fun s ↦ Real.exp (-(r*s))) (Real.exp (-(r*x))*(-r)) x := by
    simpa only [Function.comp_def,id_eq,mul_one] using (Real.hasDerivAt_exp (-(r*x))).comp x ((hasDerivAt_id x).const_mul r).fun_neg
  have hA := constancy A (fun x hx ↦ by convert ((d0 x hx).const_mul (r^2)).fun_sub (d2 x hx) using 1 <;> first | rfl | ring)
  have hB := constancy B (fun x hx ↦ by
    convert (dminus x).fun_mul ((d2 x hx).fun_add ((d1 x hx).const_mul r)) using 1 <;> first | rfl | ring)
  have hC := constancy C (fun x hx ↦ by
    convert (dplus x).fun_mul ((d2 x hx).fun_sub ((d1 x hx).const_mul r)) using 1 <;> first | rfl | ring)
  refine ⟨A p/r^2,B p/(2*r^2),C p/(2*r^2),?_⟩
  intro x hx
  rw [← hA x hx,← hB x hx,← hC x hx]
  dsimp only [A,B,C]
  rw [Real.exp_neg]
  field_simp [hr,(Real.exp_pos (r*x)).ne']
  <;> ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem chordEnds_swap (p u : (Space d)) (h : ℝ) : (chordEnds p u h).swap=chordEnds p (-u) h := by
  apply Prod.ext <;> simp [chordEnds,smul_neg,neg_smul]

theorem LiftedSection.eventually_realized_chords [ScalarJetAmplitude] (S : LiftedSection d) {p : (Space d)} (hp : p ∈ S.domain)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (D : OrientedEndpointChart S.field p) :
    let u := (S.a p)⁻¹ • S.axis p
    ∀ᶠ h in 𝓝[>] (0:ℝ), chordEnds p u h ∈ D.domain ∧
      RealizedChord S.domain S.field 1 p u h (S.axisSlice p) D.plus ∧
      RealizedChord S.domain S.field (-1) p (-u) h (S.axisSlice p) D.minus := by
  let u := (S.a p)⁻¹ • S.axis p
  obtain ⟨R,hR,hs⟩ := S.small_axial_chords hp hm
  let ρ := min D.plusRadius D.minusRadius
  have hρ : 0<ρ := lt_min D.positivePlus D.positiveMinus
  have h₁ : Continuous (fun h : ℝ ↦ h*‖u‖) := continuous_id.mul continuous_const
  have h₂ : Continuous (fun h : ℝ ↦ (Real.exp (2*h)-1)*‖u‖) := by fun_prop
  have h₃ : Continuous (fun h : ℝ ↦ chordEnds p u h) := by unfold chordEnds; fun_prop
  have hnear₁ : ∀ᶠ h in 𝓝 (0:ℝ), h*‖u‖<ρ := h₁.continuousAt (Iio_mem_nhds (by simpa using hρ : 0*‖u‖<ρ))
  have hnear₂ : ∀ᶠ h in 𝓝 (0:ℝ), (Real.exp (2*h)-1)*‖u‖<ρ :=
    h₂.continuousAt (Iio_mem_nhds (by simpa using hρ : (Real.exp (2*0)-1)*‖u‖<ρ))
  have hD : ∀ᶠ h in 𝓝 (0:ℝ), chordEnds p u h ∈ D.domain :=
    h₃.continuousAt (D.isOpen.mem_nhds (by simpa [chordEnds] using D.center))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR),
    mem_nhdsWithin_of_mem_nhds hnear₁,mem_nhdsWithin_of_mem_nhds hnear₂,mem_nhdsWithin_of_mem_nhds hD] with h hh hsmall hpos hvel hd
  have hc := hs h ⟨hh,hsmall⟩
  have hplus : AxialChord S.domain S.field 1 p u h (S.axisSlice p) := by simpa only [one_mul,u] using hc 1 (Or.inl rfl)
  have hminus : AxialChord S.domain S.field (-1) p (-u) h (S.axisSlice p) := by simpa [u,neg_smul] using hc (-1) (Or.inr rfl)
  have hP := hplus.short (hpos.trans_le (min_le_left _ _)) (hvel.trans_le (min_le_left _ _))
  have hM := hminus.short (by simpa only [norm_neg] using hpos.trans_le (min_le_right _ _))
    (by simpa only [norm_neg] using hvel.trans_le (min_le_right _ _))
  refine ⟨hd,⟨hplus,D.plusDomain _ hd,D.plusUnique _ hd _ _ hP⟩,⟨hminus,?_,?_⟩⟩
  · rw [← chordEnds_swap]; exact D.minusDomain _ hd
  · have hq : IsShortGeodesic S.field (-1) p D.minusRadius (chordEnds p u h).2 (chordEnds p u h).1
        (axialPosition p (-u) h) (axialVelocity (-u) h) := by simpa only [chordEnds,smul_neg,neg_smul,neg_neg] using hM
    rw [← chordEnds_swap]
    exact D.minusUnique _ hd _ _ hq

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

private theorem triangle (c : (Cubic d)) (h v : (Space d)) : ⟪K c v h,h⟫_ℝ =⟪K c h h,v⟫_ℝ := by
  rw [K_symm c v h,K_selfAdjoint,real_inner_comm]

theorem quartic_test {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hQ : ∀ w, obstruction c J w=0) (h v : (Space d)) :
    10*⟪K (J (K c h v)) h h,h⟫_ℝ +15*⟪K (J (K c h h)) h h,v⟫_ℝ -
    4*⟪K c h v,K (J h) h h⟫_ℝ -2*⟪K c h h,K (J v) h h⟫_ℝ -4*⟪K c h h,K (J h) v h⟫_ℝ =0 := by
  let y := fun t : ℝ ↦ h+t • v
  have hy : HasDerivAt y v 0 := by simpa [y] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add h
  have hy₀ : y 0=h := by simp [y]
  let q := fun t ↦ K c (y t) (y t)
  have dq : HasDerivAt q ((2:ℝ) • K c h v) 0 := by
    convert! hasDerivAt_K (hasDerivAt_const (0:ℝ) c) hy hy using 1
    simp only [hy₀,K_symm c v h,two_smul]; simp [K]
  let u := fun t ↦ K (J (y t)) (y t) (y t)
  have du : HasDerivAt u (K (J v) h h+K (J h) v h+K (J h) h v) 0 := by
    simpa only [u,Function.comp_apply,hy₀] using hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 hy) hy hy
  let s := fun t ↦ ⟪K (J (q t)) (y t) (y t),y t⟫_ℝ
  have ds := (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 dq) hy hy).inner ℝ hy
  have dt := dq.inner ℝ du
  have dh := (ds.const_mul 5).sub (dt.const_mul 2)
  have he : HasDerivAt (fun t ↦ 5*s t-2*⟪q t,u t⟫_ℝ) 0 0 := by
    have hz (t : ℝ) : 5*s t-2*⟪q t,u t⟫_ℝ =0 := by
      rw [← contract_obstruction,hQ,inner_zero_left]
    simp_rw [hz]; exact hasDerivAt_const _ _
  have eq := dh.unique he
  simp only [Function.comp_apply,q,u,hy₀,K_smul_coeff,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    K_symm (J (K c h h)) h v,K_symm (J h) h v,triangle] at eq
  linarith only [eq]

def elevenShift (c : (Cubic d)) (h : (Space d)) (a : ℝ) (v : (Space d)) := (11*a) • v-(4:ℝ) • K c h v

def spatialSlice (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) →L[ℝ] (Space d) :=
  ((ContinuousLinearMap.apply ℝ (Space d) h).comp ((ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) h).comp (cubicSubspace d).subtypeL)).comp J

def correction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) (a : ℝ) (l : (Space d)) :=
  let v := doubleShift c h a l
  let w := elevenShift c h a l
  (spatialSlice J h).adjoint ((5:ℝ) • w-(15:ℝ) • v)-(4:ℝ) • K (J h) h w+
    (2:ℝ) • K (J v) h h+(4:ℝ) • K (J h) h v

private theorem vector_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (h : (Space d)) (a : ℝ) (δ : (Space d)) (hk : K c h h=a • h+δ)
    (hQ : obstruction c J h=0) :
    doubleShift c h a (K (J h) h h)= -(5:ℝ) • K (J δ) h h+(4:ℝ) • K (J h) h δ := by
  unfold obstruction at hQ
  rw [hk] at hQ
  simp only [map_add,map_smul,K_add_coeff,K_smul_coeff,K_add_right,K_smul_right] at hQ
  dsimp only [doubleShift]
  linear_combination (norm := module) hQ

private theorem scalar_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (h v : (Space d)) (a : ℝ) (δ : (Space d)) (hk : K c h h=a • h+δ)
    (hQ : ∀ w, obstruction c J w=0) :
    ⟪K (J (tenShift c h a v)) h h,h⟫_ℝ +⟪elevenShift c h a v,K (J h) h h⟫_ℝ +
      15*⟪K (J δ) h h,v⟫_ℝ -2*⟪δ,K (J v) h h⟫_ℝ -4*⟪δ,K (J h) h v⟫_ℝ =0 := by
  have e := quartic_test hQ h v
  rw [hk] at e
  simp only [map_add,map_smul,K_add_coeff,K_smul_coeff,inner_add_left,real_inner_smul_left] at e
  have hp : ⟪h,K (J h) v h⟫_ℝ =⟪v,K (J h) h h⟫_ℝ := by
    calc
      _ = ⟪K (J h) v h,h⟫_ℝ := real_inner_comm _ _
      _ = ⟪K (J h) h h,v⟫_ℝ := triangle _ _ _
      _ = _ := real_inner_comm _ _
  rw [hp,real_inner_comm (K (J v) h h) h,real_inner_comm v (K (J h) h h)] at e
  simp only [tenShift,elevenShift,map_sub,map_smul,K_sub_coeff,K_smul_coeff,inner_sub_left,real_inner_smul_left,
    K_symm (J h) h v]
  linarith only [e]

theorem transport_identity {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hQ : ∀ w, obstruction c J w=0) (h : (Space d)) (a : ℝ) (l : (Space d)) :
    ⟪K (J (transport c h a l)) h h,h⟫_ℝ =⟪K c h h-a • h,correction c J h a l⟫_ℝ := by
  let δ := K c h h-a • h
  let v := doubleShift c h a l
  let w := elevenShift c h a l
  have hk : K c h h=a • h+δ := by dsimp only [δ]; abel
  have r₁ := vector_row h a δ hk (hQ h)
  have r₂ := scalar_row h v a δ hk hQ
  have he (z : (Space d)) : ⟪elevenShift c h a v,z⟫_ℝ =⟪w,doubleShift c h a z⟫_ℝ := by
    dsimp only [v,w,elevenShift,doubleShift]
    simp only [K_add_right,K_smul_right,inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    simp only [K_selfAdjoint c h]
    ring
  rw [he,r₁] at r₂
  change ⟪K (J (tenShift c h a v)) h h,h⟫_ℝ =⟪δ,(spatialSlice J h).adjoint ((5:ℝ) • w-(15:ℝ) • v)-(4:ℝ) • K (J h) h w+
    (2:ℝ) • K (J v) h h+(4:ℝ) • K (J h) h v⟫_ℝ
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right] at r₂ ⊢
  change ⟪K (J (tenShift c h a v)) h h,h⟫_ℝ =5*⟪K (J δ) h h,w⟫_ℝ -15*⟪K (J δ) h h,v⟫_ℝ -
    4*⟪δ,K (J h) h w⟫_ℝ +2*⟪δ,K (J v) h h⟫_ℝ +4*⟪δ,K (J h) h v⟫_ℝ
  rw [← K_selfAdjoint (J h) h δ w,real_inner_comm w (K (J h) h δ),real_inner_comm w (K (J δ) h h)]
  linarith only [r₂]

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

private theorem smooth_K {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set Y} {c : Y → (Cubic d)} {h u : Y → (Space d)}
    (hc : ContDiffOn ℝ ∞ c W) (hh : ContDiffOn ℝ ∞ h W) (hu : ContDiffOn ℝ ∞ u W) :
    ContDiffOn ℝ ∞ (fun q ↦ K (c q) (h q) (u q)) W := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) := (cubicSubspace d).subtypeL
  have hi := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d)) (F := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) inc
  have hs := ContDiff.comp_contDiffOn («E» := Y) (F := (Cubic d)) (G := (Space d) →L[ℝ] ((Space d) →L[ℝ] (Space d))) hi hc
  exact (hs.clm_apply hh).clm_apply hu

private theorem smooth_spatialSlice {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set Y}
    {J : Y → ((Space d) →L[ℝ] (Cubic d))} {h : Y → (Space d)} (hj : ContDiffOn ℝ ∞ J W) (hh : ContDiffOn ℝ ∞ h W) :
    ContDiffOn ℝ ∞ (fun q ↦ spatialSlice (J q) (h q)) W := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  let F := fun (i : Fin d) (q : Y) ↦ (innerSL ℝ (B i)).smulRight (K (J q (B i)) (h q) (h q))
  have hs (i : Fin d) : ContDiffOn ℝ ∞ (F i) W := contDiffOn_const.smulRight (smooth_K (hj.clm_apply contDiffOn_const) hh hh)
  apply (ContDiffOn.sum (s := Finset.univ) (fun i _ ↦ hs i)).congr
  intro q _
  apply ContinuousLinearMap.ext
  intro v
  let A := spatialSlice (J q) (h q)
  change A v=(∑ i, F i q) v
  calc
    A v = ∑ i, ⟪B i,v⟫_ℝ • A (B i) := by
      conv_lhs => rw [← B.sum_repr' v]
      simp only [map_sum,map_smul]
    _ = _ := by simp only [F,sum_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]; rfl

def phaseVector (C : (Space d) → (Cubic d)) (l : (Space d)) (q : (Space d) × (Space d)) : (Space d) × (Space d) :=
  let c := C q.1
  let h := q.2
  let a := directionProfile h c
  let g := correction c (fderiv ℝ C q.1) h a l
  (transport c h a l, (-1/3:ℝ) • (⟪h,h⟫_ℝ • g-⟪h,g⟫_ℝ • h))

theorem smooth_phaseVector {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (l : (Space d)) :
    ContDiffOn ℝ ∞ (phaseVector C l) (Ω ×ˢ (univ : Set (Space d))) := by
  let D := Ω ×ˢ (univ : Set (Space d))
  let c := fun q : (Space d) × (Space d) ↦ C q.1
  let h := (Prod.snd : (Space d) × (Space d) → (Space d))
  let a := fun q : (Space d) × (Space d) ↦ directionProfile (h q) (c q)
  let J := fun q : (Space d) × (Space d) ↦ fderiv ℝ C q.1
  have hp : MapsTo (Prod.fst : (Space d) × (Space d) → (Space d)) D Ω := fun _ H ↦ H.1
  have hc : ContDiffOn ℝ ∞ c D := hC.comp contDiffOn_fst hp
  have hh : ContDiffOn ℝ ∞ h D := contDiffOn_snd
  have hj : ContDiffOn ℝ ∞ J D := (hC.fderiv_of_isOpen hΩ (by simp)).comp contDiffOn_fst hp
  have ha : ContDiffOn ℝ ∞ a D := by simp only [a,directionProfile_apply]; exact (smooth_K hc hh hh).inner ℝ hh
  let v := fun q ↦ doubleShift (c q) (h q) (a q) l
  let w := fun q ↦ elevenShift (c q) (h q) (a q) l
  have hb := smooth_K hc hh (contDiffOn_const (c := l))
  have hv : ContDiffOn ℝ ∞ v D := ((contDiffOn_const (c := (2:ℝ))).smul hb).add (ha.smul contDiffOn_const)
  have hw : ContDiffOn ℝ ∞ w D := (((contDiffOn_const (c := (11:ℝ))).mul ha).smul contDiffOn_const).sub ((contDiffOn_const (c := (4:ℝ))).smul hb)
  have hx : ContDiffOn ℝ ∞ (fun q ↦ transport (c q) (h q) (a q) l) D :=
    ((contDiffOn_const (c := (10:ℝ))).smul (smooth_K hc hh hv)).sub (((contDiffOn_const (c := (2:ℝ))).mul ha).smul hv)
  let g := fun q ↦ correction (c q) (J q) (h q) (a q) l
  have hadj : ContDiffOn ℝ ∞ (fun q ↦ (spatialSlice (J q) (h q)).adjoint) D :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) («E» := (Space d)) (F := (Space d))).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn (smooth_spatialSlice hj hh)
  have hg : ContDiffOn ℝ ∞ g D := (((hadj.clm_apply (((contDiffOn_const (c := (5:ℝ))).smul hw).sub ((contDiffOn_const (c := (15:ℝ))).smul hv))).sub
    ((contDiffOn_const (c := (4:ℝ))).smul (smooth_K (hj.clm_apply hh) hh hw))).add
    ((contDiffOn_const (c := (2:ℝ))).smul (smooth_K (hj.clm_apply hv) hh hh))).add
    ((contDiffOn_const (c := (4:ℝ))).smul (smooth_K (hj.clm_apply hh) hh hv))
  exact hx.prodMk ((contDiffOn_const (c := (-1/3:ℝ))).smul (((hh.inner ℝ hh).smul hg).sub ((hh.inner ℝ hg).smul hh)))

theorem tangent (C : (Space d) → (Cubic d)) (l : (Space d)) (q : (Space d) × (Space d)) : ⟪q.2,(phaseVector C l q).2⟫_ℝ =0 := by
  dsimp only [phaseVector]
  simp only [real_inner_smul_right,inner_sub_right]
  ring

theorem profile_rate {C : (Space d) → (Cubic d)} (l : (Space d)) (q : (Space d) × (Space d)) (hu : ‖q.2‖=1)
    (hQ : ∀ w, obstruction (C q.1) (fderiv ℝ C q.1) w=0) :
    let v := phaseVector C l q
    directionProfile q.2 (fderiv ℝ C q.1 v.1)+3*⟪v.2,K (C q.1) q.2 q.2⟫_ℝ =0 := by
  let h := q.2
  let c := C q.1
  let a := directionProfile h c
  let g := correction c (fderiv ℝ C q.1) h a l
  have he := transport_identity hQ h a l
  dsimp only
  rw [directionProfile_apply]
  change ⟪K (fderiv ℝ C q.1 (transport c h a l)) h h,h⟫_ℝ +3*⟪(-1/3:ℝ) • (⟪h,h⟫_ℝ • g-⟪h,g⟫_ℝ • h),K c h h⟫_ℝ =0
  rw [he]
  change ⟪K c h h-a • h,g⟫_ℝ +3*⟪(-1/3:ℝ) • (⟪h,h⟫_ℝ • g-⟪h,g⟫_ℝ • h),K c h h⟫_ℝ =0
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,show ‖h‖=1 from hu,one_pow,one_mul]
  rw [real_inner_comm (K c h h) g,real_inner_comm (K c h h) h]
  dsimp only [a]
  rw [directionProfile_apply]
  ring

theorem correction_of_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {h : (Space d)} (hJ : J h=0) (hh : ∀ v, K (J v) h h=0) (a : ℝ) (l : (Space d)) :
    correction c J h a l=0 := by
  have he : spatialSlice J h=0 := by ext v : 1; exact hh v
  have h₀ (v : (Space d)) : K (0:(Cubic d)) h v=0 := rfl
  simp only [correction,he,map_zero,hJ,hh,h₀,zero_apply,smul_zero,sub_self,zero_add]

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}
abbrev AxisPhase (d : ℕ) := (Space d × Space d) × ℝ

def criticalPhaseDomain (Ω : Set (Space d)) : Set (AxisPhase d) := {v | v.1.1 ∈ Ω ∧ v.2≠0}
def criticalPhaseVector (C : (Space d) → (Cubic d)) (v : (AxisPhase d)) : (AxisPhase d) := ((v.1.2,liftStep v.2 (fderiv ℝ C v.1.1) v.1.2),0)

theorem isOpen_criticalPhaseDomain {Ω : Set (Space d)} (hΩ : IsOpen Ω) : IsOpen (criticalPhaseDomain Ω) :=
  (hΩ.preimage (continuous_fst.comp continuous_fst)).inter (isClosed_singleton.isOpen_compl.preimage continuous_snd)

theorem smooth_criticalPhaseVector {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (criticalPhaseVector C) (criticalPhaseDomain Ω) := by
  let D := criticalPhaseDomain Ω
  have hx : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ v.1.1) D := (contDiff_fst.comp contDiff_fst).contDiffOn
  have he : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ v.1.2) D := (contDiff_snd.comp contDiff_fst).contDiffOn
  have hm : MapsTo (fun v : (AxisPhase d) ↦ v.1.1) D Ω := fun _ hv ↦ hv.1
  have hJ : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ fderiv ℝ C v.1.1) D := (hc.fderiv_of_isOpen hΩ (by simp)).comp hx hm
  have hj := hJ.clm_apply he
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d)) (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hB : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ inc (fderiv ℝ C v.1.1 v.1.2)) D := hinc.comp_contDiffOn hj
  have hden : ContDiffOn ℝ ∞ (fun v : (AxisPhase d) ↦ (2*v.2)⁻¹) D :=
    (contDiffOn_const.mul contDiffOn_snd).inv (fun v hv ↦ mul_ne_zero (by norm_num) hv.2)
  exact (he.prodMk (hden.smul ((hB.clm_apply he).clm_apply he))).prodMk contDiffOn_const

theorem hasDerivAt_first_projection {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {γ : ℝ → A × B} {v : A × B} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun t ↦ (γ t).1) v.1 s :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt s h

theorem hasDerivAt_second_projection {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {γ : ℝ → A × B} {v : A × B} {s : ℝ} (h : HasDerivAt γ v s) :
    HasDerivAt (fun t ↦ (γ t).2) v.2 s :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt s h

theorem critical_phase_invariants {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ ∞ C Ω)
    (hQ : QuarticOn Ω C) {γ : ℝ → (AxisPhase d)} {b : ℝ} (hγ : MapsTo γ (Icc 0 b) (criticalPhaseDomain Ω))
    (hd : ∀ s ∈ Icc 0 b, HasDerivAt γ (criticalPhaseVector C (γ s)) s)
    (ha : (γ 0).2≠0) (hu : ‖(γ 0).1.2‖=1)
    (hcrit : K (C (γ 0).1.1) (γ 0).1.2 (γ 0).1.2=(γ 0).2 • (γ 0).1.2) :
    ∀ s ∈ Icc 0 b, (γ s).2=(γ 0).2 ∧ ‖(γ s).1.2‖=1 ∧
      K (C (γ s).1.1) (γ s).1.2 (γ s).1.2=(γ 0).2 • (γ s).1.2 := by
  let x := fun s ↦ (γ s).1.1
  let e := fun s ↦ (γ s).1.2
  let a := (γ 0).2
  have hda (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivAt (fun u ↦ (γ u).2) 0 s :=
    hasDerivAt_second_projection (hd s hs)
  have heq : ∀ s ∈ Icc 0 b, (γ s).2=a := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hda)
    (fun s hs ↦ (hda s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  have hdx (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivAt x (e s) s :=
    hasDerivAt_first_projection (hasDerivAt_first_projection (hd s hs))
  have hde (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivAt e (liftStep a (fderiv ℝ C (x s)) (e s)) s := by
    rw [← heq s hs]
    exact hasDerivAt_second_projection (hasDerivAt_first_projection (hd s hs))
  have hdom : MapsTo x (Icc 0 b) Ω := fun s hs ↦ (hγ hs).1
  have hcr := critical_lift_preserves hΩ hc (fun x hx w ↦ hQ hx w) ha x e hdom hdx hde hcrit
  have hsp := critical_lift_speed ha (fun s ↦ C (x s)) (fun s ↦ fderiv ℝ C (x s)) e hcr
    (fun s hs ↦ hQ (hdom hs) (e s)) hde
  exact fun s hs ↦ ⟨heq s hs,(hsp s hs).trans hu,hcr s hs⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

theorem hasDerivAt_profile {c : ℝ → (Cubic d)} {h : ℝ → (Space d)} {t : ℝ} {b : (Cubic d)} {v : (Space d)}
    (hc : HasDerivAt c b t) (hh : HasDerivAt h v t) : HasDerivAt (fun s ↦ directionProfile (h s) (c s))
      (directionProfile (h t) b+3*⟪v,K (c t) (h t) (h t)⟫_ℝ) t := by
  simp only [directionProfile_apply]
  convert! (hasDerivAt_K hc hh hh).inner ℝ hh using 1
  simp only [inner_add_left,K_symm (c t) v (h t),K_selfAdjoint (c t) (h t) v (h t)]
  linarith only [real_inner_comm (K (c t) (h t) (h t)) v]

theorem phase_invariants {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hQ : QuarticOn Ω C)
    (l : (Space d)) {I : Set ℝ} (hI : IsOpen I) (hconn : IsPreconnected I) (h₀ : 0 ∈ I) {γ : ℝ → (Space d) × (Space d)}
    (hdom : ∀ t ∈ I, (γ t).1 ∈ Ω) (hd : ∀ s ∈ I, HasDerivAt γ (phaseVector C l (γ s)) s)
    (hu : ‖(γ 0).2‖=1) : ∀ s ∈ I, ‖(γ s).2‖=1 ∧ directionProfile (γ s).2 (C (γ s).1)=directionProfile (γ 0).2 (C (γ 0).1) := by
  let x := fun t ↦ (γ t).1
  let e := fun t ↦ (γ t).2
  let b := fun t ↦ phaseVector C l (γ t)
  have dx (t : ℝ) (ht : t ∈ I) : HasDerivAt x (b t).1 t := hasDerivAt_first_projection (hd t ht)
  have de (t : ℝ) (ht : t ∈ I) : HasDerivAt e (b t).2 t := hasDerivAt_second_projection (hd t ht)
  have dnorm (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s ↦ ⟪e s,e s⟫_ℝ) 0 t := by
    convert! (de t ht).inner ℝ (de t ht) using 1
    have hz : ⟪e t,(b t).2⟫_ℝ =0 := tangent C l (γ t)
    linarith only [hz,real_inner_comm (e t) (b t).2]
  have un (t : ℝ) (ht : t ∈ I) : ‖e t‖=1 := by
    have H := hI.is_const_of_deriv_eq_zero hconn (fun u h ↦ (dnorm u h).differentiableAt.differentiableWithinAt)
      (fun {u} h ↦ (dnorm u h).deriv) ht h₀
    simp only [real_inner_self_eq_norm_sq,show ‖e 0‖=1 from hu,one_pow] at H
    nlinarith [norm_nonneg (e t)]
  have dv (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun s ↦ directionProfile (e s) (C (x s))) 0 t := by
    have dc := ((hC.contDiffAt (hΩ.mem_nhds (hdom t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dx t ht)
    have h := hasDerivAt_profile dc (de t ht)
    exact (profile_rate l (γ t) (un t ht) (hQ (hdom t ht))) ▸ h
  exact fun t ht ↦ ⟨un t ht,hI.is_const_of_deriv_eq_zero hconn (fun u h ↦ (dv u h).differentiableAt.differentiableWithinAt)
    (fun {u} h ↦ (dv u h).deriv) ht h₀⟩

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem active_profile_stationary {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {a : ℝ} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (ha : ∀ q ∈ Ω, amplitude (C q)=a) {p z : (Space d)} (hp : p ∈ Ω) (hu : ‖z‖=1) (hz : directionProfile z (C p)=a) (l : (Space d)) :
    directionProfile z (fderiv ℝ C p l)=0 := by
  have hb : z ∈ closedBall 0 1 := by simp [mem_closedBall,dist_zero_right,hu]
  have hm : IsLocalMax (directionProfile z ∘ C) p := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    change directionProfile z (C q)≤ directionProfile z (C p)
    rw [hz,← ha q hq]
    exact directionProfile_le_amplitude hb _
  have hd := ((hC.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have he := hm.hasFDerivAt_eq_zero ((directionProfile z).hasFDerivAt.comp p hd)
  exact congrArg (fun L : (Space d) →L[ℝ] ℝ ↦ L l) he

theorem extremal_liftStep_zero {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {a : ℝ} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hQ : QuarticOn Ω C) (ha : a≠0) (hamp : ∀ q ∈ Ω, amplitude (C q)=|a|) {p z : (Space d)}
    (hp : p ∈ Ω) (hu : ‖z‖=1) (hz : K (C p) z z=a • z) : liftStep a (fderiv ℝ C p) z=0 := by
  let J := fderiv ℝ C p
  let u := K (J z) z z
  have heval : directionProfile z (C p)=a := by rw [directionProfile_apply,hz,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]; ring
  have hneg (c : (Cubic d)) : directionProfile (-z) c= -directionProfile z c := by simp [directionProfile_apply,K]
  have hj : directionProfile z (J u)=0 := by
    by_cases hpos : 0≤ a
    · exact active_profile_stationary hΩ hC hamp hp hu (heval.trans (abs_of_nonneg hpos).symm) u
    · have he : directionProfile (-z) (C p)=|a| := by rw [hneg,heval,abs_of_neg (lt_of_not_ge hpos)]
      have H := active_profile_stationary hΩ hC hamp hp (by simpa only [norm_neg] using hu : ‖-z‖=1) he u
      rw [hneg,neg_eq_zero] at H
      exact H
  rw [directionProfile_apply] at hj
  have h := critical_axis_source ha hz (hQ hp)
  change 7*⟪K (J u) z z,z⟫_ℝ =13*⟪u,u⟫_ℝ at h
  rw [hj,real_inner_self_eq_norm_sq] at h
  have hzero : ‖u‖=0 := by nlinarith
  change (2*a)⁻¹ • u=0
  rw [norm_eq_zero.mp hzero,smul_zero]

theorem extremal_phase_straight {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {a : ℝ} (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hQ : QuarticOn Ω C) (ha : a≠0) (hamp : ∀ q ∈ Ω, amplitude (C q)=|a|) {p z : (Space d)}
    (hu : ‖z‖=1) (hz : K (C p) z z=a • z) {γ : ℝ → AxisPhase d} {t : ℝ} (ht : 0≤ t)
    (hinit : γ 0=((p,z),a)) (hdom : MapsTo γ (Icc 0 t) (criticalPhaseDomain Ω))
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt γ (criticalPhaseVector C (γ s)) s) :
    p+t • z ∈ Ω ∧ K (C (p+t • z)) z z=a • z := by
  have hi := critical_phase_invariants hΩ hC hQ hdom hd (by simpa only [hinit] using ha)
    (by simpa only [hinit] using hu) (by simpa only [hinit] using hz)
  simp only [hinit] at hi
  let e := fun s ↦ (γ s).1.2
  let x := fun s ↦ (γ s).1.1
  have de (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt e 0 s := by
    have h := hasDerivAt_second_projection (hasDerivAt_first_projection (hd s hs))
    change HasDerivAt e (liftStep (γ s).2 (fderiv ℝ C (x s)) (e s)) s at h
    rw [(hi s hs).1,extremal_liftStep_zero hΩ hC hQ ha hamp (hdom hs).1 (hi s hs).2.1 (hi s hs).2.2] at h
    exact h
  have ee : ∀ s ∈ Icc 0 t, e s=z := by
    have H := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn de) (fun s hs ↦ (de s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    simpa only [e,hinit] using H
  have dx (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt (fun r ↦ x r-r • z) 0 s := by
    have h := (hasDerivAt_first_projection (hasDerivAt_first_projection (hd s hs)))
    change HasDerivAt x (e s) s at h
    rw [ee s hs] at h
    have h' := h.sub ((hasDerivAt_id s).smul_const z)
    change HasDerivAt (x-(fun r : ℝ ↦ r • z)) 0 s
    simpa only [id_eq,one_smul,sub_self] using h'
  have hh := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn dx) (fun s hs ↦ (dx s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have hdif : x t-t • z=p := by simpa only [x,hinit,zero_smul,sub_zero] using hh t ht'
  have heq : x t=p+t • z := sub_eq_iff_eq_add.mp hdif
  have hm : x t ∈ Ω := (hdom ht').1
  have hk : K (C (x t)) (e t) (e t)=a • e t := (hi t ht').2.2
  rw [heq] at hm
  exact ⟨hm,by simpa only [heq,ee t ht'] using hk⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def transverseLinear (v : E) : E →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.id ℝ E-(innerSL ℝ v).smulRight v).prod (innerSL ℝ v)

def transverseCoordinates (p v y : E) : E × ℝ := (p,0)+transverseLinear v (y-p)

@[simp] theorem transverseCoordinates_center (p v : E) : transverseCoordinates p v p=(p,0) := by
  simp [transverseCoordinates]

theorem transverseLinear_axis {v : E} (hv : ‖v‖=1) : transverseLinear v v=(0,1) := by
  ext <;> simp [transverseLinear,hv]

theorem hasFDerivAt_transverseCoordinates (p v y : E) :
    HasFDerivAt (transverseCoordinates p v) (transverseLinear v) y := by
  have h := ((transverseLinear v).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)).const_add (p,0)
  change HasFDerivAt (fun x ↦ (p,0)+transverseLinear v (x-p)) (transverseLinear v) y
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using h

theorem contDiff_transverseCoordinates (p v : E) : ContDiff ℝ ∞ (transverseCoordinates p v) :=
  contDiff_const.add ((transverseLinear v).contDiff.comp (contDiff_id.sub contDiff_const))

theorem fderiv_time_direction {Z : E × ℝ → F} {q : E × ℝ} (hZ : DifferentiableAt ℝ Z q)
    {b : F} (ht : HasDerivAt (fun t ↦ Z (q.1,t)) b q.2) : fderiv ℝ Z q (0,1)=b := by
  have hline : HasDerivAt (fun t : ℝ ↦ (q.1,t)) (0,1) q.2 := (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hZ.hasFDerivAt.comp_hasDerivAt q.2 hline).unique ht

theorem transverse_axial_derivative {p v y : E} (hv : ‖v‖=1) {Z : E × ℝ → F}
    (hZ : DifferentiableAt ℝ Z (transverseCoordinates p v y)) {b : F}
    (ht : HasDerivAt (fun t ↦ Z ((transverseCoordinates p v y).1,t)) b (transverseCoordinates p v y).2) :
    fderiv ℝ (Z ∘ transverseCoordinates p v) y v=b := by
  rw [(hZ.hasFDerivAt.comp y (hasFDerivAt_transverseCoordinates p v y)).fderiv,
    ContinuousLinearMap.comp_apply,transverseLinear_axis hv]
  exact fderiv_time_direction hZ ht

theorem transverse_initial_derivative {p v : E} {Z : E × ℝ → E} (hZ : DifferentiableAt ℝ Z (p,0))
    (hinit : ∀ᶠ y in 𝓝 p, Z (y,0)=y) (ht : HasDerivAt (fun t ↦ Z (p,t)) v 0) :
    fderiv ℝ (Z ∘ transverseCoordinates p v) p=ContinuousLinearMap.id ℝ E := by
  let L := fderiv ℝ Z (p,0)
  have hcomp := hZ.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (0:ℝ))
  have hid : HasFDerivAt (fun y ↦ Z (y,0)) (ContinuousLinearMap.id ℝ E) p :=
    (hasFDerivAt_id p).congr_of_eventuallyEq hinit
  have hl : L ∘L .inl ℝ E ℝ=ContinuousLinearMap.id ℝ E := hcomp.unique hid
  have hleft (w : E) : L (w,0)=w := congrArg (fun A : E →L[ℝ] E ↦ A w) hl
  have htime : L (0,1)=v := fderiv_time_direction hZ ht
  have hz : HasFDerivAt Z L (transverseCoordinates p v p) := by simpa only [transverseCoordinates_center] using hZ.hasFDerivAt
  rw [(hz.comp p (hasFDerivAt_transverseCoordinates p v p)).fderiv]
  ext w
  change L (transverseLinear v w)=w
  let t := ⟪v,w⟫_ℝ
  have hsplit : transverseLinear v w=(w-t • v,0)+t • ((0,1) : E × ℝ) := by
    ext <;> simp [transverseLinear,t]
  rw [hsplit,map_add,map_smul,hleft,htime,sub_add_cancel]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

private theorem forward_lines {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} {a : ℝ}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hQ : QuarticOn Ω C) (he : ContDiffOn ℝ ∞ e Ω)
    (ha : a≠0) (hamp : ∀ q ∈ Ω, amplitude (C q)=|a|) (hu : ∀ q ∈ Ω, ‖e q‖=1)
    (hk : ∀ q ∈ Ω, K (C q) (e q) (e q)=a • e q) {p : (Space d)} (hp : p ∈ Ω) :
    ∃ (U : Set (Space d)) (r : ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧ 0< r ∧ ∀ y ∈ U, ∀ t ∈ Ico 0 r,
      y+t • e y ∈ Ω ∧ K (C (y+t • e y)) (e y) (e y)=a • e y := by
  let I := fun y : (Space d) ↦ ((y,e y),a)
  have hi : ContDiffOn ℝ ∞ I Ω := (contDiffOn_id.prodMk he).prodMk contDiffOn_const
  obtain ⟨B,F,hB,hpB,hF,hFB,h₀,hd⟩ := smooth_local_flow (isOpen_criticalPhaseDomain hΩ) (smooth_criticalPhaseVector hΩ hC)
    (show I p ∈ criticalPhaseDomain Ω from ⟨hp,ha⟩)
  let g := fun q : (Space d) × ℝ ↦ (I q.1,q.2)
  have hcI : ContinuousAt I p := hi.continuousOn.continuousAt (hΩ.mem_nhds hp)
  have hg : ContinuousAt g (p,0) := by
    change ContinuousAt (fun q : (Space d) × ℝ ↦ (I q.1,q.2)) (p,(0:ℝ))
    exact (ContinuousAt.comp (g := I) (f := Prod.fst) (x := (p,(0:ℝ))) hcI continuousAt_fst).prodMk continuousAt_snd
  obtain ⟨M,hM,N,hN,hmn⟩ := mem_nhds_prod_iff.mp (hg (hB.mem_nhds hpB))
  obtain ⟨U,hUM,hU,hpU⟩ := _root_.mem_nhds_iff.mp (inter_mem hM (hΩ.mem_nhds hp))
  obtain ⟨r,hr,hrN⟩ := Metric.mem_nhds_iff.mp hN
  refine ⟨U,r,hU,hpU,fun q h ↦ (hUM h).2,hr,?_⟩
  intro y hy t ht
  let γ := fun s ↦ F (I y,s)
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : (I y,s) ∈ B := by
    apply hmn (a := (y,s))
    exact ⟨(hUM hy).1,hrN (by simpa only [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1] using hs.2.trans_lt ht.2)⟩
  exact extremal_phase_straight hΩ hC hQ ha hamp (hu y (hUM hy).2) (hk y (hUM hy).2) ht.1
    (γ := γ) (h₀ _ (hb 0 ⟨le_rfl,ht.1⟩)) (fun s hs ↦ hFB (hb s hs)) (fun s hs ↦ hd _ (hb s hs))

theorem maximizing_lines_on_strip {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} {a : ℝ}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hQ : QuarticOn Ω C) (he : ContDiffOn ℝ ∞ e Ω)
    (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a) (hu : ∀ q ∈ Ω, ‖e q‖=1)
    (hk : ∀ q ∈ Ω, K (C q) (e q) (e q)=a • e q) {p : (Space d)} (hp : p ∈ Ω) :
    ∃ (U : Set (Space d)) (r : ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧ 0< r ∧ ∀ y ∈ U, ∀ t ∈ ball (0:ℝ) r,
      y+t • e y ∈ Ω ∧ K (C (y+t • e y)) (e y) (e y)=a • e y := by
  obtain ⟨U,r,hU,hpU,hUΩ,hr,h₁⟩ := forward_lines hΩ hC hQ he ha.ne' (fun q h ↦ (hamp q h).trans (abs_of_pos ha).symm) hu hk hp
  have hk' (q : (Space d)) (hq : q ∈ Ω) : K (C q) (-e q) (-e q)=(-a) • (-e q) := by simp [hk q hq]
  obtain ⟨V,s,hV,hpV,_,hs,h₂⟩ := forward_lines hΩ hC hQ (e := fun q ↦ -e q) he.neg (neg_ne_zero.mpr ha.ne')
    (fun q h ↦ by rw [abs_neg,abs_of_pos ha]; exact hamp q h) (fun q h ↦ by rw [norm_neg]; exact hu q h) hk' hp
  refine ⟨U ∩ V,min r s,hU.inter hV,⟨hpU,hpV⟩,fun _ h ↦ hUΩ h.1,lt_min hr hs,?_⟩
  intro y hy t ht
  have ht' : |t|< min r s := by simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
  by_cases hn : 0≤ t
  · exact h₁ y hy.1 t ⟨hn,(le_abs_self _).trans_lt (ht'.trans_le (min_le_left _ _))⟩
  · have hh := h₂ y hy.2 (-t) ⟨by linarith, (neg_le_abs _).trans_lt (ht'.trans_le (min_le_right _ _))⟩
    simpa only [neg_smul,smul_neg,neg_neg,K_neg_left,K_neg_right] using hh

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def lineSpace (W : Set ℝ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Submodule ℝ (ℝ → V) where
  carrier := {f | ContDiffOn ℝ ∞ f W ∧ ∀ x ∉ W, f x=0}
  zero_mem' := ⟨contDiffOn_const,fun _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨hf.1.add hg.1,fun x hx ↦ by simp only [Pi.add_apply,hf.2 x hx,hg.2 x hx,add_zero]⟩
  smul_mem' := fun r _ hf ↦ ⟨contDiffOn_const.smul hf.1,fun x hx ↦ by simp only [Pi.smul_apply,hf.2 x hx,smul_zero]⟩

namespace LineSpace
variable {W : Set ℝ}

def restrict (f : ℝ → V) (hf : ContDiffOn ℝ ∞ f W) : lineSpace W V :=
  ⟨W.indicator f,hf.congr (fun _ hx ↦ indicator_of_mem hx f),fun _ hx ↦ indicator_of_notMem hx f⟩

@[simp] theorem restrict_apply {f : ℝ → V} (hf : ContDiffOn ℝ ∞ f W) {x : ℝ} (hx : x ∈ W) :
    (restrict f hf).val x=f x := indicator_of_mem hx f

theorem ext_on {F G : lineSpace W V} (h : EqOn F.val G.val W) : F=G := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ W
  · exact h hx
  · exact (F.property.2 x hx).trans (G.property.2 x hx).symm

def derivative (hW : IsOpen W) : Module.End ℝ (lineSpace W V) where
  toFun F := restrict (deriv F.val) (F.property.1.deriv_of_isOpen hW (by simp))
  map_add' F G := by
    apply ext_on
    intro x hx
    change W.indicator (deriv (F.val+G.val)) x=W.indicator (deriv F.val) x+W.indicator (deriv G.val) x
    simp only [indicator_of_mem hx]
    exact deriv_add ((F.property.1.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
      ((G.property.1.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
  map_smul' r F := by
    apply ext_on
    intro x hx
    change W.indicator (deriv (r • F.val)) x=r • W.indicator (deriv F.val) x
    simp only [indicator_of_mem hx]
    exact deriv_const_smul r ((F.property.1.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))

@[simp] theorem derivative_apply (hW : IsOpen W) (F : lineSpace W V) {x : ℝ} (hx : x ∈ W) :
    ((derivative hW) F).val x=deriv F.val x := indicator_of_mem hx _

theorem pow_derivative_apply (hW : IsOpen W) (F : lineSpace W V) (n : ℕ) {x : ℝ} (hx : x ∈ W) :
    (((derivative hW)^n) F).val x=iteratedDeriv n F.val x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,derivative_apply hW _ hx,iteratedDeriv_succ]
    have he : (((derivative hW)^n) F).val =ᶠ[𝓝 x] iteratedDeriv n F.val :=
      (show ∀ᶠ y in 𝓝 x, y ∈ W from hW.mem_nhds hx).mono fun _ hy ↦ ih hy
    exact he.deriv_eq

def operator (hW : IsOpen W) : ℝ[X] →ₐ[ℝ] Module.End ℝ (lineSpace W V) := aeval (derivative hW)

theorem operator_X_pow (hW : IsOpen W) (F : lineSpace W V) (n : ℕ) {x : ℝ} (hx : x ∈ W) :
    ((operator hW (X^n)) F).val x=iteratedDeriv n F.val x := by
  simpa only [operator,map_pow,aeval_X] using pow_derivative_apply hW F n hx

end LineSpace

structure SolvesOn {W : Set ℝ} (hW : IsOpen W) (A : ℝ[X]) (f : ℝ → V) : Prop where
  smooth : ContDiffOn ℝ ∞ f W
  equation : LineSpace.operator hW A (LineSpace.restrict f smooth)=0

theorem SolvesOn.of_dvd {W : Set ℝ} {hW : IsOpen W} {A B : ℝ[X]} {f : ℝ → V}
    (H : SolvesOn hW A f) (h : A ∣ B) : SolvesOn hW B f := by
  obtain ⟨C,rfl⟩ := h
  refine ⟨H.smooth,?_⟩
  rw [mul_comm,map_mul,Module.End.mul_apply,H.equation,map_zero]

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W U : Set ℝ}

namespace LineSpace

theorem operator_monomial (hW : IsOpen W) (F : lineSpace W V) (r : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ W) :
    ((operator hW (C r*X^n)) F).val x=r • iteratedDeriv n F.val x := by
  rw [map_mul,Module.End.mul_apply]
  rw [show operator hW (C r)=(algebraMap ℝ (Module.End ℝ (lineSpace W V))) r from aeval_C _ r]
  change r • ((operator hW (X^n)) F).val x=_
  rw [operator_X_pow hW F n hx]

theorem operator_sum (hW : IsOpen W) (F : lineSpace W V) (A : ℝ[X]) {N : ℕ} (hN : A.natDegree< N) {x : ℝ} (hx : x ∈ W) :
    ((operator hW A) F).val x=∑ i ∈ Finset.range N, A.coeff i • iteratedDeriv i F.val x := by
  let e : lineSpace W V →ₗ[ℝ] V := (LinearMap.proj x).comp (lineSpace W V).subtype
  let L := (e.comp (LinearMap.applyₗ (R := ℝ) F)).comp (operator hW).toLinearMap
  have he := congrArg L (A.as_sum_range_C_mul_X_pow' hN)
  rw [map_sum] at he
  refine he.trans (Finset.sum_congr rfl (fun n _ ↦ ?_))
  exact operator_monomial hW F _ n hx

theorem iteratedDeriv_restrict (hW : IsOpen W) {f : ℝ → V} (hf : ContDiffOn ℝ ∞ f W) {x : ℝ} (hx : x ∈ W) (n : ℕ) :
    iteratedDeriv n (restrict f hf).val x=iteratedDeriv n f x := by
  have he : (restrict f hf).val =ᶠ[𝓝 x] f :=
    (show ∀ᶠ t in 𝓝 x, t ∈ W from hW.mem_nhds hx).mono fun _ ht ↦ LineSpace.restrict_apply hf ht
  exact he.iteratedDeriv_eq n

end LineSpace
open LineSpace

theorem solvesOn_iff_sum {hW : IsOpen W} {f : ℝ → V} {A : ℝ[X]} (hf : ContDiffOn ℝ ∞ f W) {N : ℕ} (hN : A.natDegree< N) :
    SolvesOn hW A f ↔ ∀ x ∈ W, ∑ i ∈ Finset.range N, A.coeff i • iteratedDeriv i f x=0 := by
  have he (x : ℝ) (hx : x ∈ W) := operator_sum hW (restrict f hf) A hN hx
  constructor
  · intro H x hx
    simpa only [H.equation,Submodule.coe_zero,Pi.zero_apply,iteratedDeriv_restrict hW hf hx] using (he x hx).symm
  · intro H
    refine ⟨hf,ext_on (fun x hx ↦ ?_)⟩
    rw [he x hx]
    change _=(0:V)
    simpa only [iteratedDeriv_restrict hW hf hx] using H x hx

theorem SolvesOn.mono {hW : IsOpen W} {A : ℝ[X]} {f : ℝ → V} (H : SolvesOn hW A f) (hU : IsOpen U) (hs : U ⊆ W) :
    SolvesOn hU A f := by
  apply (solvesOn_iff_sum (H.smooth.mono hs) (Nat.lt_succ_self _)).mpr
  exact fun x hx ↦ (solvesOn_iff_sum H.smooth (Nat.lt_succ_self _)).mp H x (hs hx)

theorem SolvesOn.congr {hW : IsOpen W} {A : ℝ[X]} {f g : ℝ → V} (H : SolvesOn hW A f) (he : EqOn f g W) :
    SolvesOn hW A g := by
  refine ⟨H.smooth.congr (fun _ hx ↦ (he hx).symm),?_⟩
  have eq : restrict g (H.smooth.congr (fun _ hx ↦ (he hx).symm))=restrict f H.smooth := ext_on (fun x hx ↦ by simp only [LineSpace.restrict_apply _ hx,he hx])
  rw [eq,H.equation]

theorem SolvesOn.add {hW : IsOpen W} {A : ℝ[X]} {f g : ℝ → V} (H : SolvesOn hW A f) (J : SolvesOn hW A g) :
    SolvesOn hW A (fun x ↦ f x+g x) := by
  refine ⟨H.smooth.add J.smooth,?_⟩
  have e : restrict (fun x ↦ f x+g x) (H.smooth.add J.smooth)=restrict f H.smooth+restrict g J.smooth := by
    apply ext_on
    intro x hx
    simp only [Submodule.coe_add,Pi.add_apply,LineSpace.restrict_apply _ hx]
  rw [e,map_add,H.equation,J.equation,add_zero]

theorem SolvesOn.smul {hW : IsOpen W} {A : ℝ[X]} {f : ℝ → V} (H : SolvesOn hW A f) (c : ℝ) :
    SolvesOn hW A (fun x ↦ c • f x) := by
  refine ⟨contDiffOn_const.smul H.smooth,?_⟩
  have e : restrict (fun x ↦ c • f x) (contDiffOn_const.smul H.smooth)=c • restrict f H.smooth := by
    apply ext_on
    intro x hx
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,LineSpace.restrict_apply _ hx]
  rw [e,map_smul,H.equation,smul_zero]

theorem solvesOn_zero (hW : IsOpen W) (A : ℝ[X]) : SolvesOn hW A (fun _ ↦ (0:V)) := by
  refine ⟨contDiffOn_const,?_⟩
  have hz : restrict (fun _ ↦ (0:V)) (contDiffOn_const (s := W))=0 :=
    ext_on (fun x hx ↦ LineSpace.restrict_apply _ hx)
  rw [hz,map_zero]

theorem SolvesOn.integrate {hW : IsOpen W} {A : ℝ[X]} {f : ℝ → V} (hf : ContDiffOn ℝ ∞ f W)
    (H : SolvesOn hW A (deriv f)) : SolvesOn hW (A*X) f := by
  have he : derivative hW (restrict f hf)=restrict (deriv f) H.smooth := by
    apply ext_on
    intro x hx
    rw [derivative_apply hW _ hx,LineSpace.restrict_apply _ hx]
    simpa only [iteratedDeriv_one] using iteratedDeriv_restrict hW hf hx 1
  refine ⟨hf,?_⟩
  rw [map_mul,Module.End.mul_apply]
  rw [show operator hW X=derivative (V := V) hW from aeval_X _,he,H.equation]

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter Metric Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

abbrev JetState (n : ℕ) (V : Type*) := Fin (n+1) → V

def companion (c : Fin (n+1) → ℝ) : JetState n V →L[ℝ] JetState n V :=
  ContinuousLinearMap.pi (Fin.lastCases (-(∑ j, c j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ V) j))
    (fun i : Fin n ↦ ContinuousLinearMap.proj i.succ))

def lineJet (f : ℝ → V) (s : ℝ) : JetState n V := fun i ↦ iteratedDeriv i.val f s

theorem hasDerivAt_lineJet {W : Set ℝ} {f : ℝ → V} {A : ℝ[X]} {hW : IsOpen W}
    (H : SolvesOn hW A f) (hA : A.Monic) (hdeg : A.natDegree=n+1) {s : ℝ} (hs : s ∈ W) :
    HasDerivAt (lineJet (n := n) f) ((companion (fun j : Fin (n+1) ↦ A.coeff j)) (lineJet f s)) s := by
  have hsm (m : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv m f) W := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero] using H.smooth
    | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen hW (by simp)
  have hd (m : ℕ) : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f s) s := by
    rw [iteratedDeriv_succ]; exact (((hsm m).contDiffAt (hW.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  induction i using Fin.lastCases with
  | cast j =>
    simpa only [companion,ContinuousLinearMap.pi_apply,Fin.lastCases_castSucc,ContinuousLinearMap.proj_apply,lineJet,Fin.val_castSucc,Fin.val_succ] using hd j.val
  | last =>
    have h := (solvesOn_iff_sum H.smooth (show A.natDegree<(n+1)+1 by omega)).mp H s hs
    have hlead : A.coeff (n+1)=1 := hdeg ▸ hA.coeff_natDegree
    rw [Finset.sum_range_succ,hlead,one_smul] at h
    have he : iteratedDeriv (n+1) f s= -(∑ j : Fin (n+1), A.coeff j • iteratedDeriv j f s) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ A.coeff k • iteratedDeriv k f s)]
      exact eq_neg_of_add_eq_zero_right h
    simpa only [companion,ContinuousLinearMap.pi_apply,Fin.lastCases_last,neg_apply,ContinuousLinearMap.sum_apply,
      smul_apply,ContinuousLinearMap.proj_apply,lineJet,Fin.val_last] using he ▸ hd n

variable [CompleteSpace V]

def companionSolution (c : Fin (n+1) → ℝ) (v : JetState n V) (s : ℝ) : V :=
  (NormedSpace.exp (s • companion c) v) 0

theorem linear_flow_eq {Y : ℝ → V} {W : Set ℝ} (hW : IsOpen W) (hc : IsPreconnected W)
    (h₀ : 0 ∈ W) (A : V →L[ℝ] V) (hY : ∀ s ∈ W, HasDerivAt Y (A (Y s)) s) {s : ℝ} (hs : s ∈ W) :
    Y s=NormedSpace.exp (s • A) (Y 0) := by
  let B := fun t : ℝ ↦ NormedSpace.exp (t • (-A))
  let F := fun t ↦ B t (Y t)
  have dF (t : ℝ) (ht : t ∈ W) : HasDerivAt F 0 t := by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t).clm_apply (hY t ht)
    convert h using 1
    change (0:V)=(B t*(-A)) (Y t)+B t (A (Y t))
    simp only [mul_apply_eq_comp,neg_apply,map_neg,neg_add_cancel]
  have H := hW.is_const_of_deriv_eq_zero hc (fun t ht ↦ (dF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (dF t ht).deriv) hs h₀
  have e₀ : F 0=Y 0 := by simp [F,B,NormedSpace.exp_zero]
  have hmul : NormedSpace.exp (s • A)*B s=1 := by
    have hr (L : V →L[ℝ] V) : L ∈ Metric.eball 0 (NormedSpace.expSeries ℝ (V →L[ℝ] V)).radius := by
      rw [NormedSpace.expSeries_radius_eq_top,Metric.eball_top_eq_univ]; exact mem_univ _
    dsimp only [B]; rw [smul_neg,← NormedSpace.exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right (hr _) (hr _),add_neg_cancel,NormedSpace.exp_zero]
  calc
    Y s = (NormedSpace.exp (s • A)*B s) (Y s) := by rw [hmul]; rfl
    _ = NormedSpace.exp (s • A) (F s) := rfl
    _ = _ := by rw [H,e₀]

theorem SolvesOn.eventually_companionSolution {W : Set ℝ} {hW : IsOpen W} {A : ℝ[X]} {f : ℝ → V} (H : SolvesOn hW A f)
    (h₀ : 0 ∈ W) (hA : A.Monic) (hdeg : A.natDegree=n+1) :
    ∀ᶠ s in 𝓝 (0:ℝ), f s=companionSolution (fun j : Fin (n+1) ↦ A.coeff j) (lineJet f 0) s := by
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h₀)
  filter_upwards [ball_mem_nhds (0:ℝ) hδ] with s hs
  have eq := linear_flow_eq (Y := lineJet (n := n) f) isOpen_ball (convex_ball (0:ℝ) δ).isPreconnected (mem_ball_self hδ)
    (companion (fun j : Fin (n+1) ↦ A.coeff j)) (fun t ht ↦ hasDerivAt_lineJet H hA hdeg (hB ht)) hs
  exact congrArg (fun z : JetState n V ↦ z 0) eq

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint
variable {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

def timeJet (F : Y × ℝ → V) : ℕ → Y × ℝ → V
  | 0 => F
  | n+1 => fun z ↦ fderiv ℝ (timeJet F n) z (0,1)

theorem smooth_timeJet {D : Set (Y × ℝ)} {F : Y × ℝ → V} (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D) (n : ℕ) :
    ContDiffOn ℝ ∞ (timeJet F n) D := by
  induction n with
  | zero => exact hF
  | succ n ih => exact (ih.fderiv_of_isOpen hD (by simp)).clm_apply contDiffOn_const

theorem timeJet_eq {D : Set (Y × ℝ)} {F : Y × ℝ → V} (hD : IsOpen D) (hF : ContDiffOn ℝ ∞ F D)
    (n : ℕ) {y : Y} {t : ℝ} (hz : (y,t) ∈ D) : timeJet F n (y,t)=iteratedDeriv n (fun s ↦ F (y,s)) t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have hd : HasDerivAt (fun s : ℝ ↦ (y,s)) (0,1) t := (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    have dh := (((smooth_timeJet hD hF n).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd
    have near : ∀ᶠ s in 𝓝 t, (y,s) ∈ D := (continuous_const.prodMk continuous_id).continuousAt (hD.mem_nhds hz)
    have he : (fun s ↦ timeJet F n (y,s))=ᶠ[𝓝 t] iteratedDeriv n (fun s ↦ F (y,s)) :=
      near.mono fun s hs ↦ ih hs
    exact dh.deriv.symm.trans (he.deriv_eq.trans (by rw [iteratedDeriv_succ]))

theorem smooth_line_initial_jet {Ω : Set Y} {C : Y → V} {u : Y → Y} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hu : ContDiffOn ℝ ∞ u Ω) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun y ↦ lineJet (n := n) (fun t ↦ C (y+t • u y)) 0) Ω := by
  let V₀ : Set (Y × ℝ) := Prod.fst ⁻¹' Ω
  let L := fun z : Y × ℝ ↦ z.1+z.2 • u z.1
  let D := V₀ ∩ L ⁻¹' Ω
  let F := C ∘ L
  have hV : IsOpen V₀ := hΩ.preimage continuous_fst
  have hL : ContDiffOn ℝ ∞ L V₀ := contDiffOn_fst.add (contDiffOn_snd.smul (hu.comp contDiffOn_fst (fun _ hx ↦ hx)))
  have hD : IsOpen D := hL.continuousOn.isOpen_inter_preimage hV hΩ
  have hF : ContDiffOn ℝ ∞ F D := hC.comp (hL.mono inter_subset_left) (fun _ hx ↦ hx.2)
  have h0 (y : Y) (hy : y ∈ Ω) : (y,(0:ℝ)) ∈ D := ⟨hy,by simpa [L] using hy⟩
  apply contDiffOn_pi.mpr
  intro i
  apply ((smooth_timeJet hD hF i.val).comp (contDiffOn_id.prodMk contDiffOn_const) h0).congr
  exact fun y hy ↦ (timeJet_eq hD hF i.val (h0 y hy)).symm

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {Y V Z T : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

structure AnalyticLineFamily (W : Set Y) (f : Y → ℝ → V) where
  Parameter : Type
  [group : NormedAddCommGroup Parameter]
  [space : NormedSpace ℝ Parameter]
  parameter : Y → Parameter
  smooth : ContDiffOn ℝ ∞ parameter W
  evaluate : Parameter × ℝ → V
  analytic : ContDiff ℝ ω evaluate
  equals : ∀ y ∈ W, ∀ s, f y s=evaluate (parameter y,s)

instance catalog_parameter_group {W : Set Y} {f : Y → ℝ → V} (L : AnalyticLineFamily W f) :
    NormedAddCommGroup L.Parameter := L.group
instance catalog_parameter_space {W : Set Y} {f : Y → ℝ → V} (L : AnalyticLineFamily W f) :
    NormedSpace ℝ L.Parameter := L.space

namespace AnalyticLineFamily
variable {W : Set Y} {f : Y → ℝ → V} {g : Y → ℝ → Z}

def spatial {p : Y → V} (hp : ContDiffOn ℝ ∞ p W) : AnalyticLineFamily W (fun y _ ↦ p y) where
  Parameter := V
  parameter := p
  smooth := hp
  evaluate := Prod.fst
  analytic := contDiff_fst
  equals _ _ _ := rfl

def time (W : Set Y) : AnalyticLineFamily W (fun _ s ↦ s) where
  Parameter := ℝ
  parameter := fun _ ↦ 0
  smooth := contDiffOn_const
  evaluate := Prod.snd
  analytic := contDiff_snd
  equals _ _ _ := rfl

def const (W : Set Y) (v : V) : AnalyticLineFamily W (fun _ _ ↦ v) := spatial (contDiffOn_const (c := v))

def prod (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y s ↦ (f y s,g y s)) where
  Parameter := F.Parameter × G.Parameter
  parameter := fun y ↦ (F.parameter y,G.parameter y)
  smooth := F.smooth.prodMk G.smooth
  evaluate := fun v ↦ (F.evaluate (v.1.1,v.2),G.evaluate (v.1.2,v.2))
  analytic := (F.analytic.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).prodMk
    (G.analytic.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  equals y hy s := Prod.ext (F.equals y hy s) (G.equals y hy s)

def map (F : AnalyticLineFamily W f) (a : V → Z) (ha : ContDiff ℝ ω a) :
    AnalyticLineFamily W (fun y s ↦ a (f y s)) where
  Parameter := F.Parameter
  parameter := F.parameter
  smooth := F.smooth
  evaluate := a ∘ F.evaluate
  analytic := ha.comp F.analytic
  equals y hy s := congrArg a (F.equals y hy s)

theorem analytic_time (F : AnalyticLineFamily W f) {y : Y} (hy : y ∈ W) : ContDiff ℝ ω (f y) := by
  rw [show f y=fun s ↦ F.evaluate (F.parameter y,s) from funext (F.equals y hy)]
  exact F.analytic.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_space (F : AnalyticLineFamily W f) (s : ℝ) : ContDiffOn ℝ ∞ (fun y ↦ f y s) W := by
  apply (F.analytic.of_le (show (∞:WithTop ℕ∞)≤ω by simp) |>.contDiffOn.comp (F.smooth.prodMk contDiffOn_const)
    (t := univ) (fun _ _ ↦ mem_univ _)).congr
  exact fun y hy ↦ F.equals y hy s

def spatialDerivative (F : AnalyticLineFamily W f) (hW : IsOpen W) :
    AnalyticLineFamily W (fun y s ↦ fderiv ℝ (fun z ↦ f z s) y) where
  Parameter := F.Parameter × (Y →L[ℝ] F.Parameter)
  parameter := fun y ↦ (F.parameter y,fderiv ℝ F.parameter y)
  smooth := F.smooth.prodMk (F.smooth.fderiv_of_isOpen hW (by simp))
  evaluate := fun q ↦ (fderiv ℝ F.evaluate (q.1.1,q.2)).comp (q.1.2.prod 0)
  analytic := by
    have hd : ContDiff ℝ ω (fderiv ℝ F.evaluate) := F.analytic.fderiv_right (by simp)
    have h₁ : ContDiff ℝ ω (fun q : (F.Parameter × (Y →L[ℝ] F.Parameter)) × ℝ ↦ fderiv ℝ F.evaluate (q.1.1,q.2)) :=
      hd.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    apply ContDiff.clm_comp h₁
    change ContDiff ℝ ω (fun q : (F.Parameter × (Y →L[ℝ] F.Parameter)) × ℝ ↦ q.1.2.prod (0 : Y →L[ℝ] ℝ))
    have he (L : Y →L[ℝ] F.Parameter) : L.prod (0 : Y →L[ℝ] ℝ)=(ContinuousLinearMap.inl ℝ F.Parameter ℝ).comp L := by ext v : 1; rfl
    simp_rw [he]
    exact contDiff_const.clm_comp (contDiff_snd.comp contDiff_fst)
  equals y hy s := by
    let g := fun z ↦ (F.parameter z,s)
    have he : (fun z ↦ f z s)=ᶠ[𝓝 y] F.evaluate ∘ g :=
      (show ∀ᶠ z in 𝓝 y, z ∈ W from hW.mem_nhds hy).mono (fun z hz ↦ F.equals z hz s)
    have hp := ((F.smooth.contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have dg : HasFDerivAt g ((fderiv ℝ F.parameter y).prod 0) y := hp.prodMk (hasFDerivAt_const s y)
    exact he.fderiv_eq.trans (((F.analytic.differentiable (by simp) _).hasFDerivAt.comp y dg).fderiv)

theorem extend_zero (F : AnalyticLineFamily W f) {y : Y} (hy : y ∈ W) {s : ℝ} (he : f y =ᶠ[𝓝 s] (fun _ ↦ 0)) :
    ∀ t, f y t=0 := by
  have eq := (F.analytic_time hy).analyticOnNhd.eq_of_eventuallyEq (contDiff_const (c := (0:V)) (n := ω)).analyticOnNhd he
  exact fun t ↦ congrFun eq t

end AnalyticLineFamily
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity
open Quartic
variable {d : ℕ}

private theorem axial_quartic_pair {C : Cubic d} {J : (Space d) →L[ℝ] Cubic d} {u x y z : (Space d)} {a b c : ℝ}
    (h₄ : ∀ v, obstruction C J v=0) (hu : K C u u=u)
    (hJ : ∀ v, K (J v) u u=0) (hU : ∀ v, K (J u) u v=0)
    (hx : K C u x=a • x) (hy : K C u y=b • y) (hz : K C u z=c • z) :
    (4*c+10-8*a-8*b)*jetEntry J u x y z+
    (4*c+20*a-8*b-4)*jetEntry J x u y z+(4*c+20*b-8*a-4)*jetEntry J y u x z=0 := by
  have h := row211_zero h₄ z u x y
  have trans (v : (Space d)) : ⟪K C u v,z⟫_ℝ =c*⟪v,z⟫_ℝ := by rw [K_selfAdjoint,hz,real_inner_smul_right]
  have hz₀ (v : (Space d)) : K C v 0=0 := map_zero _
  simp only [row211,term,K_symm C x u,K_symm C y u,hu,hx,hy,trans,map_smul,K_smul_coeff,K_smul_right,
    K_symm (J u) y u,K_symm (J u) x u,K_symm (J x) y u,K_symm (J y) x u,K_symm (J u) y x,
    hU,hJ,hz₀,inner_zero_left,real_inner_smul_left,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at h
  dsimp only [jetEntry,cubicEntry]
  linarith only [h]

theorem axial_quartic_recovery {C : Cubic d} {J : (Space d) →L[ℝ] Cubic d} {u x y z : (Space d)} {a b c : ℝ}
    (h₄ : ∀ v, obstruction C J v=0) (hu : K C u u=u)
    (hJ : ∀ v, K (J v) u u=0) (hU : ∀ v, K (J u) u v=0)
    (hx : K C u x=a • x) (hy : K C u y=b • y) (hz : K C u z=c • z) :
    3*(5-2*(a+b+c))*jetEntry J u x y z+
      (20*a-2*b-2*c-4)*jetEntry J x u y z+
      (20*b-2*c-2*a-4)*jetEntry J y u z x+
      (20*c-2*a-2*b-4)*jetEntry J z u x y=0 := by
  have h₁ := axial_quartic_pair h₄ hu hJ hU hx hy hz
  have h₂ := axial_quartic_pair h₄ hu hJ hU hy hz hx
  have h₃ := axial_quartic_pair h₄ hu hJ hU hz hx hy
  have cyc (l i j k : (Space d)) : jetEntry J l j k i=jetEntry J l i j k := by
    rw [jetEntry_swap₂ J l j k i,jetEntry_swap₁ J l j i k]
  rw [cyc u x y z] at h₂
  rw [← cyc u z x y] at h₃
  rw [jetEntry_swap₂ J y u x z] at h₁
  rw [jetEntry_swap₂ J z u y x] at h₂
  rw [jetEntry_swap₂ J x u z y] at h₃
  linarith only [h₁,h₂,h₃]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

theorem translationSource_neg (C : (Space d) → Cubic d) (p u l w o : (Space d)) (s : ℝ) :
    translationSource C p (-u) l w o s=translationSource C p u l w o (-s) := by
  simp only [translationSource,secondProduct,smul_neg,neg_smul,K_neg_left,K_neg_right,neg_neg]

theorem tiltSource_neg (C : (Space d) → Cubic d) (p u l w o : (Space d)) (s : ℝ) :
    tiltSource C p (-u) l w o s= -tiltSource C p u l w o (-s) := by
  simp only [tiltSource,firstProduct,smul_neg,neg_smul,K_neg_left,inner_neg_right]

theorem OrientedEndpointChart.reflected_response {Ω : Set (Space d)} {C : (Space d) → Cubic d} {p u : (Space d)} {h : ℝ}
    {B : (Space d) →L[ℝ] (Space d)} (D : OrientedEndpointChart C p) (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hd : chordEnds p u h ∈ D.domain) (J : RealizedChord Ω C 1 p u h B D.plus)
    (L : RealizedChord Ω C (-1) p (-u) h B D.minus)
    (l w o : (Space d)) {b c : ℝ} (hw : B w=b • w) (ho : B o=c • o)
    (T R : ChordProfile (1-2*b)) (h₁ : R.value (-h)=T.value h) (h₂ : R.value h=T.value (-h)) :
    let Q := translationSource C p u l w o
    let P := tiltSource C p u l w o
    VanishingResponse (1-2*c) h (fun s ↦ -T.value s*Q s+R.value s*Q (-s)-
      2*(T.slope s*P s+R.slope s*P (-s))) := by
  obtain ⟨x,v,hx,ex⟩ := J.projected_response hΩ hC l w o hw ho T
  obtain ⟨y,z,hy,ey⟩ := L.projected_response hΩ hC l w o hw ho R
  refine ⟨fun s ↦ x s+y s,fun s ↦ v s+z s,?_,?_⟩
  · convert hx.add hy using 1
    funext s
    rw [translationSource_neg,tiltSource_neg]
    ring
  · change x _+y _=0
    rw [ex,ey,h₁,h₂,← chordEnds_swap,← inner_add_right]
    have he := D.mixed_variation_law hd (l,l) (T.value (-h) • w,T.value h • w)
    simp only [Prod.swap_prod_mk] at he
    rw [he,inner_zero_right]

def Endpoint.constantProfile (κ : ℝ) : ChordProfile κ where
  value := fun _ ↦ 1
  slope := fun _ ↦ 0
  first s := hasDerivAt_const s 1
  second s := by simpa only [mul_zero] using hasDerivAt_const s (0:ℝ)

theorem LiftedSection.eventually_reflected_responses [ScalarJetAmplitude] (S : LiftedSection d) {p : (Space d)}
    (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) (D : OrientedEndpointChart S.field p)
    (l w o : (Space d)) {b c : ℝ} (hw : S.axisSlice p w=b • w) (ho : S.axisSlice p o=c • o) :
    let u := (S.a p)⁻¹ • S.axis p
    let Q := translationSource S.field p u l w o
    let P := tiltSource S.field p u l w o
    let κ := 1-2*b
    ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse (1-2*c) h (fun s ↦ -Q s+Q (-s)) ∧
      VanishingResponse (1-2*c) h (fun s ↦ -tiltValue κ h s*Q s+(1-tiltValue κ h s)*Q (-s)-
        2*(tiltFactor κ h*Real.exp (κ*s))*(P s-P (-s))) := by
  dsimp only
  filter_upwards [S.eventually_realized_chords hp hm D] with h ⟨hd,J,L⟩
  have hp₁ := D.reflected_response S.isOpen S.smooth hd J L l w o hw ho
    (constantProfile _) (constantProfile _) rfl rfl
  let T := rightTilt (1-2*b) h
  have hleft : T.value (-h)=0 := tiltValue_left _ _
  have hright : T.value h=1 := tiltValue_right _ J.positive
  have hp₂ := D.reflected_response S.isOpen S.smooth hd J L l w o hw ho T T.complement
    (by simp [ChordProfile.complement,hleft,hright]) (by simp [ChordProfile.complement,hleft,hright])
  refine ⟨?_,?_⟩
  · simpa only [constantProfile,neg_mul,one_mul,zero_mul,add_zero,sub_zero,mul_zero] using hp₁
  · convert hp₂ using 1
    funext s
    dsimp only [T,rightTilt,ChordProfile.complement]
    ring

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Polynomial
namespace EuclideanMidpointRigidity.Endpoint

def responsePolynomial (η a b c d h : ℝ) : ℝ[X] :=
  C (h^3)*v₁ a+C (h^4)*v₂ η a b+C (h^5)*v₃ η a b c+C (h^6)*v₄ η a b c d

theorem responsePolynomial_endpoint (η a b c d h x : ℝ) (hx : x= -1 ∨ x=1) :
    (responsePolynomial η a b c d h).eval x=0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficient_endpoints η a b c d x hx
  simp [responsePolynomial,h₁,h₂,h₃,h₄]

theorem responsePolynomial_equation (η a b c d h x : ℝ) :
    let p := responsePolynomial η a b c d h
    p.derivative.derivative.eval x=h*η*p.derivative.eval x+h^2*sourceTaylor a b c d (h*x)-
      h^7*η*(v₄ η a b c d).derivative.eval x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficient_equations η a b c d
  simp only [responsePolynomial,derivative_add,derivative_C_mul,h₁,h₂,h₃,h₄,eval_add,eval_mul,
    eval_C,eval_X,eval_pow,sourceTaylor]
  ring

theorem polynomial_interval_bound (p : ℝ[X]) : ∃ L : ℝ, 0≤ L ∧ ∀ x ∈ Icc (-1:ℝ) 1, |p.eval x|≤ L := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    p.continuous.continuousOn.abs
  exact ⟨_,abs_nonneg _,fun t ht ↦ hx ht⟩

theorem responsePolynomial_slope_bound (η a b c d : ℝ) :
    ∃ L : ℝ, 0≤ L ∧ ∀ h ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (-1:ℝ) 1,
      |(responsePolynomial η a b c d h).derivative.eval x|≤ L*h^3 := by
  obtain ⟨L₁,h₁,e₁⟩ := polynomial_interval_bound (v₁ a).derivative
  obtain ⟨L₂,h₂,e₂⟩ := polynomial_interval_bound (v₂ η a b).derivative
  obtain ⟨L₃,h₃,e₃⟩ := polynomial_interval_bound (v₃ η a b c).derivative
  obtain ⟨L₄,h₄,e₄⟩ := polynomial_interval_bound (v₄ η a b c d).derivative
  refine ⟨L₁+L₂+L₃+L₄,by positivity,?_⟩
  intro h hh x hx
  have hp (n : ℕ) (hn : 3≤ n) (v L : ℝ) (hv : |v|≤ L) : |h^n*v|≤ L*h^3 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hh.1 n),mul_comm]
    exact mul_le_mul hv (pow_le_pow_of_le_one hh.1 hh.2 hn) (pow_nonneg hh.1 _) ((abs_nonneg _).trans hv)
  simp only [responsePolynomial,derivative_add,derivative_C_mul,eval_add,eval_mul,eval_C]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)).trans
  simp only [add_mul]
  exact add_le_add (add_le_add (add_le_add (hp 3 (by decide) _ _ (e₁ x hx)) (hp 4 (by decide) _ _ (e₂ x hx)))
    (hp 5 (by decide) _ _ (e₃ x hx))) (hp 6 (by decide) _ _ (e₄ x hx))

theorem responsePolynomial_midpoint (η a b c d : ℝ) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ h : ℝ,
      (responsePolynomial η a b c d h).eval (h/2-h^3/12)=
        h^4*fourth η a b+h^6*sixth η a b c d+h^8*r h := by
  let A := a/6
  let B := η*a/24+b/12
  let D := η*a/12
  let F := η^2*a/120+η*b/60+c/20
  let G := η^2*a/36
  let H := η^3*a/720+η^2*b/360+η*c/120+d/30
  let I := η^3*a/144
  let J := 7*η^3*a/720-η^2*b/120-η*c/40
  let r := fun h : ℝ ↦
    let g := 1/2-h^2/12;
    -(A*(g^2+g/2+1/4)-D*(g+1/2)-F+G)/12+
      B*g^4-G*g^3+J*g^2+h^2*(F*g^5-I*g^4)+h^4*H*g^6
  refine ⟨r,by dsimp [r]; fun_prop,?_⟩
  intro h
  simp only [responsePolynomial,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one,v₁,v₂,v₃,v₄,
    fourth_eq,sixth_eq,r,A,B,D,F,G,H,I,J]
  ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

theorem scalar_dirichlet_small_drift {y v f : ℝ → ℝ} {k R : ℝ} (hk : |k|≤1/4)
    (dy : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt y (v t) t)
    (dv : ∀ t ∈ Icc (-1:ℝ) 1, HasDerivAt v (k*v t+f t) t)
    (hf : ∀ t ∈ Icc (-1:ℝ) 1, |f t|≤ R) (hl : y (-1)=0) (hr : y 1=0) :
    ∀ t ∈ Icc (-1:ℝ) 1, |y t|≤8*R := by
  let T := Icc (-1:ℝ) 1
  have hne : T.Nonempty := ⟨0,by norm_num [T]⟩
  obtain ⟨c,hc,hm⟩ := isCompact_Icc.exists_isMaxOn hne (HasDerivAt.continuousOn dv).abs
  have hV (t : ℝ) (ht : t ∈ T) : |v t|≤|v c| := hm ht
  obtain ⟨z,hz,dz⟩ := exists_hasDerivAt_eq_zero (by norm_num : (-1:ℝ)<1)
    (HasDerivAt.continuousOn dy) (hl.trans hr.symm) (fun x hx ↦ dy x (Ioo_subset_Icc_self hx))
  have hTz : z ∈ T := Ioo_subset_Icc_self hz
  have diam {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) : ‖a-b‖≤2 := by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩
  have hd (t : ℝ) (ht : t ∈ T) : ‖k*v t+f t‖≤|k| * |v c|+R := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV t ht) (abs_nonneg _)) (hf t ht))
  have hR : 0≤ R := (abs_nonneg (f c)).trans (hf c hc)
  have slope := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht ↦ (dv t ht).hasDerivWithinAt) hd
    (convex_Icc (-1:ℝ) 1) hTz hc
  rw [dz,sub_zero,Real.norm_eq_abs] at slope
  have hvc := slope.trans (mul_le_mul_of_nonneg_left (diam hc hTz) (by positivity))
  have hb : |v c|≤4*R := by nlinarith only [hvc,mul_le_mul_of_nonneg_right hk (abs_nonneg (v c))]
  intro t ht
  have hpos := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs ↦ (dy s hs).hasDerivWithinAt)
    (fun s hs ↦ (show ‖v s‖≤|v c| from hV s hs)) (convex_Icc (-1:ℝ) 1) (left_mem_Icc.mpr (by norm_num)) ht
  rw [hl,sub_zero,Real.norm_eq_abs] at hpos
  have hdist := diam ht (left_mem_Icc.mpr (by norm_num) : (-1:ℝ) ∈ T)
  linarith only [hpos.trans (mul_le_mul_of_nonneg_left hdist (abs_nonneg _)),hb]

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity.Endpoint

theorem scaled_line_mem {h t : ℝ} (hh : 0≤ h) (ht : t ∈ Icc (-1:ℝ) 1) : h*t ∈ Icc (-h) h := by
  exact ⟨by simpa using mul_le_mul_of_nonneg_left ht.1 hh,by simpa using mul_le_mul_of_nonneg_left ht.2 hh⟩

theorem scaled_midpoint_mem {h : ℝ} (hh : 0< h) : Real.log (Real.cosh h)/h ∈ Icc (-1:ℝ) 1 := by
  have hb := chordParameter_bounds hh.le (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
  rw [chordParameter_half] at hb
  exact ⟨(le_div_iff₀ hh).mpr (by simpa using hb.1),(div_le_iff₀ hh).mpr (by simpa using hb.2)⟩

theorem dirichlet_polynomial_comparison {f : ℝ → ℝ} {a b c d : ℝ} (hf : HasFourCoefficients f a b c d) (η : ℝ) :
    ∃ M : ℝ, 0≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h f →
      |(responsePolynomial η a b c d h).eval (Real.log (Real.cosh h)/h)|≤ M*h^7 := by
  obtain ⟨ρ,K,hρ,hK,hf⟩ := hf
  obtain ⟨L,hL,hl⟩ := polynomial_interval_bound (v₄ η a b c d).derivative
  let M := K+|η| * L
  have hM : 0≤ M := by dsimp [M]; positivity
  refine ⟨8*M,by positivity,?_⟩
  have near : ∀ᶠ h in 𝓝 (0:ℝ), |h*η|<1/4 :=
    (continuous_id.mul continuous_const).abs.continuousAt (Iio_mem_nhds (by norm_num : |0*η|<(1:ℝ)/4))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ),mem_nhdsWithin_of_mem_nhds near] with h hpos hsmall hη
  intro ⟨X,V,hsol,hmid⟩
  have hh : 0< h := hpos
  let p := responsePolynomial η a b c d h
  let y := fun t ↦ X (h*t)-p.eval t
  let v := fun t ↦ h*V (h*t)-p.derivative.eval t
  let g := fun t ↦ h^2*(f (h*t)-sourceTaylor a b c d (h*t))+h^7*η*(v₄ η a b c d).derivative.eval t
  have dh (t : ℝ) : HasDerivAt (fun s ↦ h*s) h t := by simpa using (hasDerivAt_id t).const_mul h
  have dy (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : HasDerivAt y (v t) t := by
    have H := ((hsol.position _ (scaled_line_mem hh.le ht)).comp t (dh t)).fun_sub (p.hasDerivAt t)
    convert H using 1 <;> first | rfl | dsimp [v]; ring
  have dv (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : HasDerivAt v (h*η*v t+g t) t := by
    have H := (((hsol.velocity _ (scaled_line_mem hh.le ht)).comp t (dh t)).const_mul h).fun_sub (p.derivative.hasDerivAt t)
    change HasDerivAt v (h*((η*V (h*t)+f (h*t))*h)-p.derivative.derivative.eval t) t at H
    convert H using 1
    change _=h*((η*V (h*t)+f (h*t))*h)-p.derivative.derivative.eval t
    have he := responsePolynomial_equation η a b c d h t
    change p.derivative.derivative.eval t=_ at he
    rw [he]
    dsimp only [v,g,p]
    ring
  have hg (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : |g t|≤ M*h^7 := by
    have ht' := scaled_line_mem hh.le ht
    have hab : |h*t|≤ h := abs_le.mpr ht'
    have hsource := (hf _ (hab.trans_lt hsmall)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hab 5) hK)
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_of_nonneg (pow_nonneg hh.le 2),abs_of_nonneg (pow_nonneg hh.le 7)]
    calc
      _ ≤ h^2*(K*h^5)+(h^7*|η|)*L := add_le_add (mul_le_mul_of_nonneg_left hsource (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (hl t ht) (by positivity))
      _ = _ := by dsimp [M]; ring
  have hlft : y (-1)=0 := by simp only [y,p,mul_neg_one,hsol.left,responsePolynomial_endpoint _ _ _ _ _ _ _ (Or.inl rfl),sub_self]
  have hrgt : y 1=0 := by simp only [y,p,mul_one,hsol.right,responsePolynomial_endpoint _ _ _ _ _ _ _ (Or.inr rfl),sub_self]
  let z := Real.log (Real.cosh h)/h
  have hz : h*z=Real.log (Real.cosh h) := by dsimp [z]; field_simp
  have H := scalar_dirichlet_small_drift hη.le dy dv hg hlft hrgt z (scaled_midpoint_mem hh)
  change |X (h*z)-p.eval z|≤_ at H
  rw [hz,hmid,zero_sub,abs_neg] at H
  simpa only [mul_assoc] using H

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped Topology
namespace EuclideanMidpointRigidity.Endpoint

private theorem midpoint_evaluation_error (η a b c d : ℝ) :
    ∃ M : ℝ, 0≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let p := responsePolynomial η a b c d h
      |p.eval (h/2-h^3/12)-p.eval (Real.log (Real.cosh h)/h)|≤ M*h^7 := by
  obtain ⟨ρ,K,hρ,hK,hlog⟩ := log_cosh_coefficients
  obtain ⟨L,hL,hder⟩ := responsePolynomial_slope_bound η a b c d
  refine ⟨L*K,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with h hpos hsmall hsmall₁
  have hh : 0< h := hpos
  have h₁ : h≤1 := hsmall₁.le
  let z := Real.log (Real.cosh h)/h
  let t := h/2-h^3/12
  let p := responsePolynomial η a b c d h
  have hz : z ∈ Icc (-1:ℝ) 1 := scaled_midpoint_mem hh
  have ht : t ∈ Icc (-1:ℝ) 1 := by
    have hb : h^3≤1 := pow_le_one₀ hh.le h₁
    dsimp only [t]; constructor <;> nlinarith only [hh,h₁,hb,pow_nonneg hh.le 3]
  have hlog' := hlog h (by rwa [abs_of_pos hh])
  rw [abs_of_pos hh] at hlog'
  have he : Real.log (Real.cosh h)-sourceTaylor 0 (1/2) 0 (-1/12) h=h*(z-t) := by
    dsimp [z,t,sourceTaylor]; field_simp; ring
  rw [he,abs_mul,abs_of_pos hh] at hlog'
  have hdist : |t-z|≤ K*h^4 := by
    rw [abs_sub_comm]
    apply le_of_mul_le_mul_left (a := h) _ hh
    nlinarith only [hlog']
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ Icc (-1:ℝ) 1) ↦ (p.hasDerivAt x).hasDerivWithinAt)
    (fun x hx ↦ (show ‖p.derivative.eval x‖≤ L*h^3 from hder h ⟨hh.le,h₁⟩ x hx))
    (convex_Icc (-1:ℝ) 1) hz ht
  change |p.eval t-p.eval z|≤_
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hd
  exact (hd.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans_eq (by ring)

theorem vanishing_response_coefficients {f : ℝ → ℝ} {a b c d η : ℝ} (hf : HasFourCoefficients f a b c d)
    (hvan : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h f) : fourth η a b=0 ∧ sixth η a b c d=0 := by
  obtain ⟨A,hA,ha⟩ := dirichlet_polynomial_comparison hf η
  obtain ⟨B,hB,hb⟩ := midpoint_evaluation_error η a b c d
  obtain ⟨r,hr,he⟩ := responsePolynomial_midpoint η a b c d
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hr.continuousOn
  let V := fourth η a b
  let W := sixth η a b c d
  have bound : ∀ᶠ h in 𝓝[>] (0:ℝ), |h^4*V+h^6*W|≤(A+B+L)*h^7 := by
    filter_upwards [ha,hb,hvan,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with h hsol herr hvan hpos hsmall
    have hh : 0< h := hpos
    let p := responsePolynomial η a b c d h
    let t := h/2-h^3/12
    let z := Real.log (Real.cosh h)/h
    have hterms : h^4*V+h^6*W=(p.eval t-p.eval z)+p.eval z-h^8*r h := by
      rw [sub_add_cancel]; dsimp only [p,t,V,W]; rw [he]; ring
    have hlr : |r h|≤ L := hL h ⟨hh.le,hsmall.le⟩
    have rem : |h^8*r h|≤ L*h^7 := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hh.le 8),mul_comm]
      exact mul_le_mul hlr (pow_le_pow_of_le_one hh.le hsmall.le (by decide : 7≤8)) (pow_nonneg hh.le _) ((abs_nonneg _).trans hlr)
    rw [hterms]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
    change _≤_
    have hv := add_le_add (add_le_add herr (hsol hvan)) rem
    exact hv.trans_eq (by ring)
  obtain ⟨δ,hδ,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp bound
  have hcs := horner_coefficients_zero ([0,0,0,0,V,0,W] : List ℝ) (M := A+B+L) hδ (by
    intro h hh hd
    have hbound := hb (show h ∈ Ioo 0 δ from ⟨hh,hd⟩)
    change |h^4*V+h^6*W|≤(A+B+L)*h^7 at hbound
    change |horner [0,0,0,0,V,0,W] h|≤(A+B+L)*h^7
    rwa [show horner [0,0,0,0,V,0,W] h=h^4*V+h^6*W by simp only [horner,smul_eq_mul]; ring])
  exact ⟨hcs V (by simp),hcs W (by simp)⟩

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

def tiltRate (κ : ℝ) := 21*κ^2+42*κ+1

theorem tiltRate_pos {κ : ℝ} (hκ : 0≤κ) : 0< tiltRate κ := by unfold tiltRate; positivity

theorem oddTilt_rate_conditions {W : Set ℝ} {f : ℝ → ℝ} {η κ p : ℝ} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W) (hp : p ∈ W)
    (hv : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (oddTilt κ f p)) :
    (η-2*κ-2)*iteratedDeriv 1 f p=0 ∧
    (η=2*κ+2 → iteratedDeriv 3 f p=tiltRate κ*iteratedDeriv 1 f p) := by
  obtain ⟨h₄,h₆⟩ := vanishing_response_coefficients (oddTilt_coefficients hW hf hp κ) hv
  rw [fourth_eq] at h₄
  rw [sixth_eq] at h₆
  refine ⟨by linarith only [h₄],?_⟩
  rintro rfl
  unfold tiltRate
  linarith only [h₆]

theorem oddTilt_differential_equation {W : Set ℝ} {f : ℝ → ℝ} {η κ : ℝ} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ∞ f W)
    (hv : ∀ p ∈ W, ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (oddTilt κ f p)) :
    ∀ p ∈ W, iteratedDeriv 3 f p=tiltRate κ*iteratedDeriv 1 f p := by
  have hr (p : ℝ) (hp : p ∈ W) := oddTilt_rate_conditions hW hf hp (hv p hp)
  by_cases hη : η=2*κ+2
  · exact fun p hp ↦ (hr p hp).2 hη
  have hn : η-2*κ-2≠0 := fun hz ↦ hη (by linarith)
  have hd (q : ℝ) (hq : q ∈ W) : deriv f q=0 := by
    simpa only [iteratedDeriv_one] using (mul_eq_zero.mp (hr q hq).1).resolve_left hn
  intro p hp
  have he : deriv f =ᶠ[𝓝 p] (fun _ ↦ (0:ℝ)) := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono (fun q hq ↦ hd q hq)
  change iteratedDeriv (2+1) f p=_
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq 2,iteratedDeriv_one,hd p hp,mul_zero]
  simp

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def smoothCoefficients (W : Set X) : Subring (X → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f W}
  add_mem' := fun hf hg ↦ ContDiffOn.add hf hg
  zero_mem' := contDiffOn_const
  neg_mem' := fun hf ↦ ContDiffOn.neg hf
  mul_mem' := fun hf hg ↦ ContDiffOn.mul hf hg
  one_mem' := contDiffOn_const

abbrev SmoothCoefficient (W : Set X) : Type _ := smoothCoefficients W

namespace SmoothPolynomial
variable {W : Set X} {n : ℕ}

def evaluateCoefficient (x : X) : (SmoothCoefficient W) →+* ℝ :=
  (Pi.evalRingHom (fun _ : X ↦ ℝ) x).comp (smoothCoefficients W).subtype

def specialize (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (x : X) : MvPolynomial (Fin n) ℝ := MvPolynomial.map (evaluateCoefficient x) f

@[simp] theorem specialize_pderiv (f : (MvPolynomial (Fin n) (SmoothCoefficient W))) (i : Fin n) (x : X) :
    specialize (MvPolynomial.pderiv i f) x=MvPolynomial.pderiv i (specialize f x) := by
  exact MvPolynomial.pderiv_map.symm

end SmoothPolynomial
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

theorem contDiffOn_cubic_entry {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) (u v w : (Space d)) :
    ContDiffOn ℝ ∞ (fun p ↦ ⟪K (C p) u v,w⟫_ℝ) W := by
  let inc : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d))
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) inc
  have hi : ContDiffOn ℝ ∞ (inc ∘ C) W := ContDiff.comp_contDiffOn
    («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hinc hc
  exact ((hi.clm_apply contDiffOn_const).clm_apply contDiffOn_const).inner ℝ contDiffOn_const

def cubicCoordinate {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hc : ContDiffOn ℝ ∞ C W) (i j k : Fin d) :
    SmoothCoefficient W := ⟨_,contDiffOn_cubic_entry hc ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j) ((EuclideanSpace.basisFun (Fin d) ℝ) k)⟩

theorem expand_cubic (c : (Cubic d)) (v : (Space d)) :
    ⟪K c v v,v⟫_ℝ = ∑ i, ∑ j, ∑ k, ⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ * v i * v j * v k := by
  have hv : ∑ i, v i • (EuclideanSpace.basisFun (Fin d) ℝ) i=v := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have flip (i j k : Fin d) : ⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) i⟫_ℝ =⟪K c ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ := by
    rw [K_symm c ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),K_selfAdjoint,real_inner_comm,K_symm c ((EuclideanSpace.basisFun (Fin d) ℝ) j) ((EuclideanSpace.basisFun (Fin d) ℝ) i)]
  calc
    _ = ⟪K c (∑ i, v i • (EuclideanSpace.basisFun (Fin d) ℝ) i) (∑ j, v j • (EuclideanSpace.basisFun (Fin d) ℝ) j),∑ k, v k • (EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ := by rw [hv]
    _ = _ := by
      simp only [K,map_sum,map_smul,sum_apply,smul_apply,
        sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum]
      simp only [mul_comm,mul_left_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [show ⟪c.val ((EuclideanSpace.basisFun (Fin d) ℝ) k) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) i⟫_ℝ =⟪c.val ((EuclideanSpace.basisFun (Fin d) ℝ) i) ((EuclideanSpace.basisFun (Fin d) ℝ) j),(EuclideanSpace.basisFun (Fin d) ℝ) k⟫_ℝ from flip i j k]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

def Endpoint.reflectedTilt (κ h : ℝ) (Q P : ℝ → ℝ) (p s : ℝ) :=
  -tiltValue κ h s*Q (p+s)+(1-tiltValue κ h s)*Q (p-s)-
    2*(tiltFactor κ h*Real.exp (κ*s))*(P (p+s)-P (p-s))

structure RulingResponseLaws (W : Set ℝ) (η κ : ℝ) (Q P : ℝ → ℝ) : Prop where
  smoothQ : ContDiffOn ℝ ∞ Q W
  smoothP : ContDiffOn ℝ ∞ P W
  translation : ∀ p ∈ W, ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (oddTilt 0 Q p)
  tilt : ∀ p ∈ W, ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (reflectedTilt κ h Q P p)

theorem RulingResponseLaws.translation_equation {W : Set ℝ} {η κ : ℝ} {Q P : ℝ → ℝ}
    (H : RulingResponseLaws W η κ Q P) (hW : IsOpen W) :
    ∀ x ∈ W, iteratedDeriv 3 Q x=iteratedDeriv 1 Q x := by
  simpa only [tiltRate,zero_pow (by decide : 2≠0),mul_zero,add_zero,zero_add,one_mul] using
    oddTilt_differential_equation hW H.smoothQ H.translation

theorem LiftedSection.ruling_responses [ScalarJetAmplitude] (S : LiftedSection d) {p : (Space d)} (hp : p ∈ S.domain)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q)) :
    let u := (S.a p)⁻¹ • S.axis p
    ∃ W : Set ℝ, IsOpen W ∧ 0 ∈ W ∧ ∀ (l w o : (Space d)) (b c : ℝ),
      S.axisSlice p w=b • w → S.axisSlice p o=c • o →
      RulingResponseLaws W (1-2*c) (1-2*b) (translationSource S.field p u l w o) (tiltSource S.field p u l w o) := by
  let u := (S.a p)⁻¹ • S.axis p
  let line := displacementLine p u
  obtain ⟨U,δ,_,hpU,hδ,hr⟩ := S.local_straight_rulings hp hm
  let W := (fun t : ℝ ↦ t*(S.a p)⁻¹) ⁻¹' ball 0 δ
  have hW : IsOpen W := isOpen_ball.preimage (continuous_id.mul continuous_const)
  have h₀ : 0 ∈ W := by simpa only [W,mem_preimage,zero_mul,mem_ball,dist_self] using hδ
  have hline : ContDiff ℝ ∞ line := by change ContDiff ℝ ∞ (fun t : ℝ ↦ p+t • u); fun_prop
  have rul (t : ℝ) (ht : t ∈ W) : line t ∈ S.domain ∧ S.axis (line t)=S.axis p ∧
      S.axisSlice (line t)=S.axisSlice p ∧ S.a (line t)=S.a p := by
    simpa only [line,u,displacementLine,smul_smul] using hr p hpU (t*(S.a p)⁻¹) ht
  have maps : MapsTo line W S.domain := fun t ht ↦ (rul t ht).1
  refine ⟨W,hW,h₀,?_⟩
  intro l w o b c hw ho
  have hJ : ContDiffOn ℝ ∞ (fderiv ℝ S.field) S.domain := S.smooth.fderiv_of_isOpen S.isOpen (by simp)
  have hK : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ S.field)) S.domain := hJ.fderiv_of_isOpen S.isOpen (by simp)
  have hQ := contDiffOn_cubic_entry ((hK.clm_apply (g := fun _ ↦ w) contDiffOn_const).clm_apply (g := fun _ ↦ l) contDiffOn_const) u u o
  have hP := contDiffOn_cubic_entry (hJ.clm_apply (g := fun _ ↦ l) contDiffOn_const) u w o
  have hsources (t : ℝ) (ht : t ∈ W) :
      ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse (1-2*c) h (oddTilt 0 (translationSource S.field p u l w o) t) ∧
        VanishingResponse (1-2*c) h (reflectedTilt (1-2*b) h (translationSource S.field p u l w o) (tiltSource S.field p u l w o) t) := by
    obtain ⟨htd,he,hB,ha⟩ := rul t ht
    obtain ⟨D⟩ := hc _ htd
    have e := S.eventually_reflected_responses htd hm D l w o (hB ▸ hw) (hB ▸ ho)
    dsimp only at e
    rw [ha,he] at e
    rw [show (S.a p)⁻¹ • S.axis p=u from rfl] at e
    have hl (s : ℝ) : line t+s • u=p+(t+s) • u := by simp [line,displacementLine,add_smul,add_assoc]
    filter_upwards [e] with h ⟨e₁,e₂⟩
    constructor
    · apply (e₁.smul (-1)).congr
      intro s _
      simp only [oddTilt,zero_mul,Real.exp_zero,one_mul,translationSource,hl,sub_eq_add_neg]
      ring
    · apply e₂.congr
      intro s _
      simp only [reflectedTilt,translationSource,tiltSource,hl,sub_eq_add_neg]
  refine ⟨?_,?_,fun t ht ↦ (hsources t ht).mono fun _ e ↦ e.1,fun t ht ↦ (hsources t ht).mono fun _ e ↦ e.2⟩
  · change ContDiffOn ℝ ∞ (fun x ↦ ⟪o,K (fderiv ℝ (fderiv ℝ S.field) (line x) w l) u u⟫_ℝ) W
    simpa only [Function.comp_def,real_inner_comm o] using hQ.comp hline.contDiffOn maps
  · change ContDiffOn ℝ ∞ (fun x ↦ ⟪o,K (fderiv ℝ S.field (line x) l) u w⟫_ℝ) W
    simpa only [Function.comp_def,real_inner_comm o] using hP.comp hline.contDiffOn maps

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open Quartic
variable {d : ℕ}

def lineEntry (C : (Space d) → Cubic d) (p u x y z : (Space d)) (s : ℝ) := cubicEntry (C (p+s • u)) x y z

theorem hasDerivAt_lineEntry {Ω : Set (Space d)} {C : (Space d) → Cubic d} (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ ∞ C Ω)
    (p u x y z : (Space d)) (t : ℝ) (ht : p+t • u ∈ Ω) :
    HasDerivAt (lineEntry C p u x y z) (jetEntry (fderiv ℝ C (p+t • u)) u x y z) t := by
  have dl : HasDerivAt (displacementLine p u) u t := by
    change HasDerivAt (fun s : ℝ ↦ p+s • u) u t
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const u).const_add p
  have dc := ((hc.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dl
  have dK := hasDerivAt_K dc (hasDerivAt_const t x) (hasDerivAt_const t y)
  have h := dK.inner ℝ (hasDerivAt_const t z)
  change HasDerivAt (fun s ↦ ⟪K (C (p+s • u)) x y,z⟫_ℝ) ⟪K (fderiv ℝ C (p+t • u) u) x y,z⟫_ℝ t
  simpa only [K,Function.comp_def,displacementLine,map_zero,zero_apply,zero_add,add_zero,inner_zero_right] using h

namespace LiftedSection
variable (S : LiftedSection d)

def axialDirection (p : (Space d)) := (S.a p)⁻¹ • S.axis p

theorem product_axialDirection (p : (Space d)) (v : (Space d)) : K (S.field p) (S.axialDirection p) v=S.axisSlice p v := by
  change _=K (S.cubic p) (S.axis p) v
  rw [axialDirection,K_smul_left,cubic,K_smul_coeff]

theorem normalized_line_data [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    let u := S.axialDirection p
    K (S.field p) u u=u ∧ (∀ l, K (fderiv ℝ S.field p l) u u=0) ∧
      ∀ v, K (fderiv ℝ S.field p u) u v=0 := by
  obtain ⟨hj,_,hRate⟩ := S.weighted_ruling hp hm
  refine ⟨?_,?_,?_⟩
  · rw [S.product_axialDirection]
    change S.axisSlice p ((S.a p)⁻¹ • S.axis p)=_
    rw [map_smul]
    have he : S.axisSlice p (S.axis p)=S.axis p := by
      change K (S.cubic p) (S.axis p) (S.axis p)=S.axis p
      simpa only [one_smul] using S.normalized_axis hp
    rw [he]
    rfl
  · intro l
    simp only [axialDirection,K_smul_left,K_smul_right,hj,smul_zero]
  · intro v
    have h := congrArg (fun B : (Space d) →L[ℝ] (Space d) ↦ B v) hRate
    change K (S.normalizedJet p (S.axis p)) (S.axis p) v=0 at h
    simp only [normalizedJet,smul_apply,K_smul_coeff] at h
    simp only [axialDirection,map_smul,K_smul_coeff,K_smul_left,h,smul_zero]

theorem local_normalized_line [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    let u := S.axialDirection p
    ∃ W : Set ℝ, IsOpen W ∧ 0 ∈ W ∧ ∀ t ∈ W, p+t • u ∈ S.domain ∧
      S.axialDirection (p+t • u)=u ∧ S.axisSlice (p+t • u)=S.axisSlice p := by
  obtain ⟨U,δ,_,hpU,hδ,hr⟩ := S.local_straight_rulings hp hm
  let W := (fun t : ℝ ↦ t*(S.a p)⁻¹) ⁻¹' ball 0 δ
  refine ⟨W,isOpen_ball.preimage (continuous_id.mul continuous_const),by simpa [W] using hδ,?_⟩
  intro t ht
  have hh := hr p hpU (t*(S.a p)⁻¹) ht
  change _ ∈ S.domain ∧ _ ∧ _ at hh
  simp only [displacementLine,← smul_smul] at hh
  exact ⟨hh.1,by simp only [axialDirection,hh.2.1,hh.2.2.2],hh.2.2.1⟩

theorem line_recovery [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q) :
    let u := S.axialDirection p
    ∃ W : Set ℝ, IsOpen W ∧ 0 ∈ W ∧ ∀ t ∈ W, ∀ (x y z : (Space d)) (a b c : ℝ),
      S.axisSlice p x=a • x → S.axisSlice p y=b • y → S.axisSlice p z=c • z →
      3*(5-2*(a+b+c))*deriv (lineEntry S.field p u x y z) t+
      (20*a-2*b-2*c-4)*tiltSource S.field p u x y z t+
      (20*b-2*c-2*a-4)*tiltSource S.field p u y z x t+
      (20*c-2*a-2*b-4)*tiltSource S.field p u z x y t=0 := by
  let u := S.axialDirection p
  obtain ⟨W,hW,h₀,hr⟩ := S.local_normalized_line hp hm
  refine ⟨W,hW,h₀,?_⟩
  intro t ht x y z a b c hx hy hz
  let q := p+t • u
  obtain ⟨hd,hu,hB⟩ := hr t ht
  obtain ⟨he,hJ,hU⟩ := S.normalized_line_data hd hm
  rw [hu] at he hJ hU
  have huq : S.axialDirection q=u := hu
  have hbq : S.axisSlice q=S.axisSlice p := hB
  have ev (v : (Space d)) : K (S.field q) u v=S.axisSlice p v := by rw [← huq,S.product_axialDirection,hbq]
  have r := axial_quartic_recovery (S.equations.quartic hd) he hJ hU ((ev x).trans hx) ((ev y).trans hy) ((ev z).trans hz)
  rw [(hasDerivAt_lineEntry S.isOpen S.smooth p u x y z t hd).deriv]
  simpa only [tiltSource,firstProduct,jetEntry,cubicEntry,real_inner_comm z,real_inner_comm x,real_inner_comm y] using r

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Endpoint

def differenceWeight (t : ℝ) := 1+Real.exp t+Real.exp (-t)

def lineDifference (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  f (x+3*t)-f x-differenceWeight t*(f (x+2*t)-f (x+t))

def differenceDomain (W : Set ℝ) (t : ℝ) : Set ℝ :=
  ((W ∩ (fun x ↦ x+t) ⁻¹' W) ∩ (fun x ↦ x+2*t) ⁻¹' W) ∩ (fun x ↦ x+3*t) ⁻¹' W

theorem isOpen_differenceDomain {W : Set ℝ} (hW : IsOpen W) (t : ℝ) : IsOpen (differenceDomain W t) :=
  ((hW.inter (hW.preimage (continuous_id.add continuous_const))).inter
    (hW.preimage (continuous_id.add continuous_const))).inter (hW.preimage (continuous_id.add continuous_const))

theorem smooth_lineDifference {W : Set ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f W) (t : ℝ) :
    ContDiffOn ℝ ∞ (lineDifference t f) (differenceDomain W t) := by
  have shift (a : ℝ) (hm : ∀ x ∈ differenceDomain W t, x+a ∈ W) :
      ContDiffOn ℝ ∞ (fun x ↦ f (x+a)) (differenceDomain W t) :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn hm
  exact ((shift (3*t) fun _ hx ↦ hx.2).sub (hf.mono (fun _ hx ↦ hx.1.1.1))).sub
    (contDiffOn_const.mul ((shift (2*t) fun _ hx ↦ hx.1.2).sub (shift t fun _ hx ↦ hx.1.1.2)))

theorem iteratedDeriv_lineDifference {W : Set ℝ} {f : ℝ → ℝ} {x t : ℝ}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hx : x ∈ differenceDomain W t) (n : ℕ) :
    iteratedDeriv n (lineDifference t f) x=lineDifference t (iteratedDeriv n f) x := by
  let g := fun a : ℝ ↦ fun y ↦ f (y+a)
  have hs (a : ℝ) (ha : x+a ∈ W) : ContDiffAt ℝ n (g a) x :=
    ((hf.contDiffAt (hW.mem_nhds ha)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)).comp x (contDiffAt_id.add contDiffAt_const)
  have h₀ : ContDiffAt ℝ n f x := (hf.contDiffAt (hW.mem_nhds hx.1.1.1)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)
  have h₁ := hs t hx.1.1.2
  have h₂ := hs (2*t) hx.1.2
  have h₃ := hs (3*t) hx.2
  have ha : ContDiffAt ℝ n (g (3*t)-f) x := h₃.sub h₀
  have hb : ContDiffAt ℝ n (g (2*t)-g t) x := h₂.sub h₁
  have hz : ContDiffAt ℝ n (fun y ↦ differenceWeight t*((g (2*t)-g t) y)) x := contDiffAt_const.mul hb
  change iteratedDeriv n ((g (3*t)-f)-(fun y ↦ differenceWeight t*((g (2*t)-g t) y))) x=_
  rw [iteratedDeriv_sub ha hz,iteratedDeriv_sub h₃ h₀,
    iteratedDeriv_const_mul_field,iteratedDeriv_sub h₂ h₁]
  simp only [g,iteratedDeriv_comp_add_const,lineDifference]

theorem lineDifference_exponential {W : Set ℝ} {f : ℝ → ℝ} {x t a b c : ℝ}
    (hx : x ∈ differenceDomain W t) (he : ∀ z ∈ W, f z=a+b*Real.exp z+c*Real.exp (-z)) :
    lineDifference t f x=0 := by
  rw [lineDifference,he _ hx.2,he _ hx.1.1.1,he _ hx.1.2,he _ hx.1.1.2]
  have he₂ : Real.exp (2*t)=(Real.exp t)^2 := by rw [two_mul,Real.exp_add,pow_two]
  have he₃ : Real.exp (3*t)=(Real.exp t)^3 := by rw [show 3*t=2*t+t by ring,Real.exp_add,he₂]; ring
  simp only [differenceWeight,Real.exp_neg,Real.exp_add,he₂,he₃]
  field_simp [(Real.exp_pos x).ne',(Real.exp_pos t).ne']
  <;> ring

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Endpoint

private theorem reflectedTilt_difference (κ h t x s : ℝ) (Q P : ℝ → ℝ) :
    lineDifference t (fun y ↦ reflectedTilt κ h Q P y s) x=
      reflectedTilt κ h (lineDifference t Q) (lineDifference t P) x s := by
  have ha (a : ℝ) : x+a+s=x+s+a := by ring
  have hs (a : ℝ) : x+a-s=x-s+a := by ring
  dsimp only [lineDifference,reflectedTilt]
  rw [ha (3*t),hs (3*t),ha (2*t),hs (2*t),ha t,hs t]
  ring

theorem RulingResponseLaws.mono {W U : Set ℝ} {η κ : ℝ} {Q P : ℝ → ℝ} (H : RulingResponseLaws W η κ Q P) (hU : U ⊆ W) :
    RulingResponseLaws U η κ Q P :=
  ⟨H.smoothQ.mono hU,H.smoothP.mono hU,fun x hx ↦ H.translation x (hU hx),fun x hx ↦ H.tilt x (hU hx)⟩

theorem RulingResponseLaws.difference_tilt {W : Set ℝ} {η κ : ℝ} {Q P : ℝ → ℝ}
    (H : RulingResponseLaws W η κ Q P) (hW : IsOpen W) (hc : IsPreconnected W) (t : ℝ) :
    ∀ x ∈ differenceDomain W t, ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (oddTilt κ (lineDifference t P) x) := by
  intro x hx
  have hode (y : ℝ) (hy : y ∈ W) : iteratedDeriv 3 Q y=(1:ℝ)^2*iteratedDeriv 1 Q y := by simpa using H.translation_equation hW y hy
  obtain ⟨a,b,c,he⟩ := exponential_form_of_third hW hc H.smoothQ hx.1.1.1 one_ne_zero hode
  have he' (y : ℝ) (hy : y ∈ W) : Q y=a+b*Real.exp y+c*Real.exp (-y) := by simpa using he y hy
  have hq (y : ℝ) (hy : y ∈ differenceDomain W t) := lineDifference_exponential hy he'
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_differenceDomain hW t).mem_nhds hx)
  filter_upwards [H.tilt x hx.1.1.1,H.tilt (x+t) hx.1.1.2,H.tilt (x+2*t) hx.1.2,H.tilt (x+3*t) hx.2,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with h h₀ h₁ h₂ h₃ hpos hsmall
  have hh : 0< h := hpos
  have hshift (hval : ℝ) (habs : |hval|≤ h) : x+hval ∈ differenceDomain W t := by
    apply hball
    simpa only [mem_ball,Real.dist_eq,add_sub_cancel_left] using habs.trans_lt hsmall
  have hd := (h₃.add (h₀.smul (-1))).add (((h₂.add (h₁.smul (-1))).smul (-differenceWeight t)))
  apply (hd.smul ((-2*tiltFactor κ h)⁻¹)).congr
  intro s hs
  have eQ₁ := hq _ (hshift s (abs_le.mpr hs))
  have eQ₂ := hq _ (hshift (-s) (by simpa only [abs_neg] using abs_le.mpr hs))
  let ea := fun y ↦ reflectedTilt κ h Q P y s
  have hcomb : ea (x+3*t)+(-1)*ea x+(-differenceWeight t)*(ea (x+2*t)+(-1)*ea (x+t))=
      reflectedTilt κ h (lineDifference t Q) (lineDifference t P) x s := by
    rw [← reflectedTilt_difference]
    change _=ea (x+3*t)-ea x-differenceWeight t*(ea (x+2*t)-ea (x+t))
    ring
  change (-2*tiltFactor κ h)⁻¹*(ea (x+3*t)+(-1)*ea x+(-differenceWeight t)*(ea (x+2*t)+(-1)*ea (x+t)))=_
  rw [hcomb]
  dsimp only [reflectedTilt,oddTilt]
  rw [eQ₁,show x-s=x+(-s) by ring,eQ₂]
  field_simp [tiltFactor_ne_zero (κ := κ) hh]
  <;> ring

theorem RulingResponseLaws.difference_equation {W : Set ℝ} {η κ : ℝ} {Q P : ℝ → ℝ}
    (H : RulingResponseLaws W η κ Q P) (hW : IsOpen W) (hc : IsPreconnected W) {x t : ℝ}
    (hx : x ∈ differenceDomain W t) :
    lineDifference t (fun y ↦ iteratedDeriv 3 P y-tiltRate κ*iteratedDeriv 1 P y) x=0 := by
  have he := oddTilt_differential_equation (isOpen_differenceDomain hW t) (smooth_lineDifference H.smoothP t)
    (H.difference_tilt hW hc t) x hx
  rw [iteratedDeriv_lineDifference hW H.smoothP hx,iteratedDeriv_lineDifference hW H.smoothP hx] at he
  dsimp only [lineDifference] at he ⊢
  linarith only [he]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

private theorem derivative_differenceWeight (n : ℕ) :
    iteratedDeriv (n+1) differenceWeight 0=1+(-1:ℝ)^(n+1) := by
  let A := fun s : ℝ ↦ Real.exp (1*s)
  let B := fun s : ℝ ↦ Real.exp ((-1)*s)
  have hA : ContDiff ℝ ∞ A := by dsimp [A]; fun_prop
  have hB : ContDiff ℝ ∞ B := by dsimp [B]; fun_prop
  have he : differenceWeight=(fun s ↦ 1+(A+B) s) := by funext s; simp [A,B,differenceWeight,add_assoc]
  rw [he,iteratedDeriv_const_add (by omega) 1,iteratedDeriv_add (hA.contDiffAt.of_le (by simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl (n + 1)))
    (hB.contDiffAt.of_le (by simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl (n + 1)))]
  simp only [A,B,iteratedDeriv_exp_const_mul,mul_zero,Real.exp_zero,mul_one,one_pow]

theorem differential_equation_of_difference {W : Set ℝ} {f : ℝ → ℝ} {p : ℝ}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hp : p ∈ W)
    (hzero : ∀ᶠ t in 𝓝 (0:ℝ), lineDifference t f p=0) : iteratedDeriv 3 f p=iteratedDeriv 1 f p := by
  let F := fun a : ℝ ↦ fun t ↦ f (p+t*a)
  let A := F 3-F 0
  let B := F 2-F 1
  have hs (a : ℝ) : ContDiffAt ℝ ∞ (F a) 0 := by
    have h := hf.contDiffAt (hW.mem_nhds hp)
    exact (show ContDiffAt ℝ ∞ f (p+0*a) by simpa using h).comp 0
      (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const))
  have dF (a : ℝ) (n : ℕ) : iteratedDeriv n (F a) 0=a^n*iteratedDeriv n f p := by
    simpa only [F,smul_eq_mul,zero_mul,add_zero,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      iteratedDeriv_spatial_line hW hf p a 0 (by simpa using hp) n
  have dA (n : ℕ) : iteratedDeriv n A 0=(3^n-0^n)*iteratedDeriv n f p := by
    rw [show A=F 3-F 0 from rfl,iteratedDeriv_sub ((hs _).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) ((hs _).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)),dF,dF]
    ring
  have dB (n : ℕ) : iteratedDeriv n B 0=(2^n-1^n)*iteratedDeriv n f p := by
    rw [show B=F 2-F 1 from rfl,iteratedDeriv_sub ((hs _).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) ((hs _).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)),dF,dF]
    ring
  have hA : ContDiffAt ℝ 3 A 0 := ((hs 3).sub (hs 0)).of_le (by rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top)
  have hB : ContDiffAt ℝ 3 B 0 := ((hs 2).sub (hs 1)).of_le (by rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top)
  have hK : ContDiff ℝ ∞ differenceWeight := by change ContDiff ℝ ∞ (fun t : ℝ ↦ 1+Real.exp t+Real.exp (-t)); fun_prop
  have hfun : (fun t ↦ lineDifference t f p)=A-differenceWeight*B := by
    funext t
    simp only [lineDifference,A,B,F,Pi.sub_apply,Pi.mul_apply,mul_zero,add_zero,mul_one,mul_comm t]
  have h0 : iteratedDeriv 3 (A-differenceWeight*B) 0=0 := by
    rw [← hfun]
    have he : (fun t ↦ lineDifference t f p)=ᶠ[𝓝 (0:ℝ)] (fun _ ↦ (0:ℝ)) := hzero
    exact (he.iteratedDeriv_eq 3).trans (by simp)
  have hKB : ContDiffAt ℝ 3 (differenceWeight*B) 0 := (hK.contDiffAt.of_le (by rw [← WithTop.coe_ofNat (α := ℕ∞) 3]; exact WithTop.coe_le_coe.mpr le_top)).mul hB
  rw [iteratedDeriv_sub hA hKB,iteratedDeriv_mul (hK.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 3)) hB,dA] at h0
  have d₀ : iteratedDeriv 0 differenceWeight 0=3 := by norm_num [differenceWeight]
  have d₁ := derivative_differenceWeight 0
  have d₂ := derivative_differenceWeight 1
  have d₃ := derivative_differenceWeight 2
  norm_num [Finset.sum_range_succ,Nat.choose,dB,d₀,d₁,d₂,d₃] at h0
  rw [iteratedDeriv_one]
  linarith only [h0]

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Endpoint

theorem Endpoint.iteratedDeriv_iterated (n m : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv n (iteratedDeriv m f)=iteratedDeriv (n+m) f := by
  simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]

theorem RulingResponseLaws.tilt_equation {W : Set ℝ} {η κ : ℝ} {Q P : ℝ → ℝ}
    (H : RulingResponseLaws W η κ Q P) (hW : IsOpen W) {p : ℝ} (hp : p ∈ W) :
    iteratedDeriv 6 P p=(tiltRate κ+1)*iteratedDeriv 4 P p-tiltRate κ*iteratedDeriv 2 P p := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hp)
  let U := ball p δ
  have hpU : p ∈ U := mem_ball_self hδ
  let F := iteratedDeriv 3 P
  let G := iteratedDeriv 1 P
  let r := tiltRate κ
  let V := F-(fun y ↦ r*G y)
  have hF := smooth_line_derivative hW H.smoothP 3
  have hG := smooth_line_derivative hW H.smoothP 1
  have smooth : ContDiffOn ℝ ∞ V W := hF.sub (contDiffOn_const.mul hG)
  have near (a : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), p+a*t ∈ U :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt (isOpen_ball.mem_nhds (by simpa using hpU : p+a*0 ∈ U))
  have he : ∀ᶠ t in 𝓝 (0:ℝ), lineDifference t V p=0 := by
    filter_upwards [near 1,near 2,near 3] with t h₁ h₂ h₃
    exact (H.mono hsub).difference_equation isOpen_ball (convex_ball p δ).isPreconnected
      (show p ∈ differenceDomain U t from ⟨⟨⟨hpU,by simpa using h₁⟩,h₂⟩,h₃⟩)
  have heq := differential_equation_of_difference hW smooth hp he
  have dV (n : ℕ) : iteratedDeriv n V p=iteratedDeriv (n+3) P p-r*iteratedDeriv (n+1) P p := by
    have h₁ : ContDiffAt ℝ n F p := (hF.contDiffAt (hW.mem_nhds hp)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)
    have h₂ : ContDiffAt ℝ n (fun y ↦ r*G y) p := contDiffAt_const.mul ((hG.contDiffAt (hW.mem_nhds hp)).of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))
    rw [show V=F-(fun y ↦ r*G y) from rfl,iteratedDeriv_sub h₁ h₂,iteratedDeriv_const_mul_field]
    simp only [F,G,iteratedDeriv_iterated]
  rw [dV,dV] at heq
  change iteratedDeriv 6 P p-r*iteratedDeriv 4 P p=iteratedDeriv 4 P p-r*iteratedDeriv 2 P p at heq
  change _=(r+1)*_-r*_
  linarith only [heq]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Polynomial
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

namespace LiftedSection
variable (S : LiftedSection d)

def tiltOperator (p : (Space d)) : (Space d) →L[ℝ] (Space d) := ContinuousLinearMap.id ℝ (Space d)-
  (2:ℝ) • (S.axisSlice p-InnerProductSpace.rankOne ℝ (S.axis p) (S.axis p))

def rateOperator (p : (Space d)) : (Space d) →L[ℝ] (Space d) := (21:ℝ) • (S.tiltOperator p).comp (S.tiltOperator p)+
  (42:ℝ) • S.tiltOperator p+ContinuousLinearMap.id ℝ (Space d)

theorem smooth_tiltOperator_apply {v : (Space d) → (Space d)} (hv : ContDiffOn ℝ ∞ v S.domain) :
    ContDiffOn ℝ ∞ (fun p ↦ S.tiltOperator p (v p)) S.domain := by
  change ContDiffOn ℝ ∞ (fun p ↦ v p-(2:ℝ) • (S.axisSlice p (v p)-⟪S.axis p,v p⟫_ℝ • S.axis p)) S.domain
  exact hv.sub ((contDiffOn_const (c := (2:ℝ))).smul ((S.contDiffOn_axisSlice.clm_apply hv).sub ((S.smoothAxis.inner ℝ hv).smul S.smoothAxis)))

theorem smooth_rateOperator_apply (v : (Space d)) : ContDiffOn ℝ ∞ (fun p ↦ S.rateOperator p v) S.domain := by
  have ha := S.smooth_tiltOperator_apply (v := fun _ ↦ v) contDiffOn_const
  change ContDiffOn ℝ ∞ (fun p ↦ (21:ℝ) • S.tiltOperator p (S.tiltOperator p v)+(42:ℝ) • S.tiltOperator p v+v) S.domain
  exact (((contDiffOn_const (c := (21:ℝ))).smul (S.smooth_tiltOperator_apply ha)).add ((contDiffOn_const (c := (42:ℝ))).smul ha)).add contDiffOn_const

def rateMatrix : Matrix (Fin d) (Fin d) (SmoothCoefficient S.domain) :=
  fun i j ↦ ⟨fun p ↦ ⟪(EuclideanSpace.basisFun (Fin d) ℝ) i,S.rateOperator p ((EuclideanSpace.basisFun (Fin d) ℝ) j)⟫_ℝ,contDiffOn_const.inner ℝ (S.smooth_rateOperator_apply _)⟩

theorem specialized_rateMatrix (p : (Space d)) : S.rateMatrix.map (SmoothPolynomial.evaluateCoefficient p)=
    LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin d) ℝ)).toBasis ((EuclideanSpace.basisFun (Fin d) ℝ)).toBasis (S.rateOperator p).toLinearMap := by
  ext i j
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]
  rfl

def rulingPolynomial (p : (Space d)) : ℝ[X] :=
  X^3*(X^2-1)*((S.rateOperator p).toLinearMap.charpoly.comp (X^2))

def smoothRulingPolynomial : Polynomial (SmoothCoefficient S.domain) :=
  X^3*(X^2-1)*(S.rateMatrix.charpoly.comp (X^2))

theorem specialize_rulingPolynomial (p : (Space d)) :
    S.smoothRulingPolynomial.map (SmoothPolynomial.evaluateCoefficient p)=S.rulingPolynomial p := by
  simp only [smoothRulingPolynomial,rulingPolynomial,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_comp,← Matrix.charpoly_map,S.specialized_rateMatrix,
    LinearMap.charpoly_toMatrix]

theorem smooth_rulingPolynomial_coeff (n : ℕ) : ContDiffOn ℝ ∞ (fun p ↦ (S.rulingPolynomial p).coeff n) S.domain := by
  have he (p : (Space d)) : (S.rulingPolynomial p).coeff n=(S.smoothRulingPolynomial.coeff n).val p := by
    rw [← S.specialize_rulingPolynomial,Polynomial.coeff_map]; rfl
  simp only [he]
  exact (S.smoothRulingPolynomial.coeff n).property

end LiftedSection

namespace LiftedSection.RulingFrame
variable {S : LiftedSection d} {p : Space d} {ι : Type*} [Fintype ι] [DecidableEq ι] (F : RulingFrame S p ι)

def exponentSquare (i : ι) := if i=F.axial then tiltRate 1 else tiltRate (1-2*F.value i)

theorem exponentSquare_pos (i : ι) : 0< F.exponentSquare i := by
  by_cases hi : i=F.axial
  · simp only [exponentSquare,if_pos hi]; apply tiltRate_pos; norm_num
  · simp only [exponentSquare,if_neg hi]; apply tiltRate_pos; linarith [(F.bounds i hi).2]

theorem rate_eigen (hp : p ∈ S.domain) (i : ι) : S.rateOperator p (F.basis i)=F.exponentSquare i • F.basis i := by
  let r := if i=F.axial then 1 else 1-2*F.value i
  have htilt : S.tiltOperator p (F.basis i)=r • F.basis i := by
    change F.basis i-(2:ℝ) • (S.axisSlice p (F.basis i)-⟪S.axis p,F.basis i⟫_ℝ • S.axis p)=_
    by_cases hi : i=F.axial
    · subst i
      simp only [r,if_pos rfl,F.axis_eq,real_inner_self_eq_norm_sq,S.unit p hp,one_pow,one_smul]
      have he : S.axisSlice p (S.axis p)=S.axis p := by
        change K (S.cubic p) (S.axis p) (S.axis p)=S.axis p
        simpa only [one_smul] using S.normalized_axis hp
      simp [he]
    · have hz : ⟪S.axis p,F.basis i⟫_ℝ =0 := by rw [← F.axis_eq]; exact F.basis.orthonormal.inner_eq_zero (Ne.symm hi)
      rw [F.eigen,hz,zero_smul,sub_zero]
      simp only [r,if_neg hi]
      module
  have her : F.exponentSquare i=tiltRate r := by by_cases hi : i=F.axial <;> simp [r,exponentSquare,hi]
  change (21:ℝ) • S.tiltOperator p (S.tiltOperator p (F.basis i))+(42:ℝ) • S.tiltOperator p (F.basis i)+F.basis i=_
  rw [htilt,map_smul,htilt,her]
  dsimp only [tiltRate]
  module

theorem charpoly_rates (hp : p ∈ S.domain) :
    (S.rateOperator p).toLinearMap.charpoly=∏ i, (X-C (F.exponentSquare i)) := by
  have e : LinearMap.toMatrix F.basis.toBasis F.basis.toBasis (S.rateOperator p).toLinearMap=Matrix.diagonal F.exponentSquare := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis,ContinuousLinearMap.coe_coe,F.rate_eigen hp,
      map_smul,F.basis.toBasis.repr_self,Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.single_apply,Matrix.diagonal_apply]
    by_cases h : i=j <;> simp [h,Ne.symm]
  rw [← LinearMap.charpoly_toMatrix _ F.basis.toBasis,e,Matrix.charpoly_diagonal]

end LiftedSection.RulingFrame
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Polynomial
open scoped ContDiff
namespace EuclideanMidpointRigidity
open Endpoint

def Endpoint.tiltPolynomial (κ : ℝ) : ℝ[X] := X^2*(X^2-1)*(X^2-C (tiltRate κ))

theorem RulingResponseLaws.solves_tilt {W : Set ℝ} {η κ : ℝ} {Q P : ℝ → ℝ} (H : RulingResponseLaws W η κ Q P)
    (hW : IsOpen W) : SolvesOn hW (tiltPolynomial κ) P := by
  let F := LineSpace.restrict P H.smoothP
  have ep : tiltPolynomial κ=X^6-C (tiltRate κ+1)*X^4+C (tiltRate κ)*X^2 := by
    simp only [tiltPolynomial,map_add,map_one]
    ring
  refine ⟨H.smoothP,LineSpace.ext_on (fun x hx ↦ ?_)⟩
  change ((LineSpace.operator hW (tiltPolynomial κ)) F).val x=0
  rw [ep,map_add,map_sub]
  simp only [LinearMap.add_apply,LinearMap.sub_apply,Submodule.coe_add,Submodule.coe_sub,Pi.add_apply,Pi.sub_apply,
    LineSpace.operator_X_pow hW F _ hx,LineSpace.operator_monomial hW F _ _ hx,F,
    LineSpace.iteratedDeriv_restrict hW H.smoothP hx,smul_eq_mul]
  linarith only [H.tilt_equation hW hx]

namespace LiftedSection
variable {d : ℕ} (S : LiftedSection d)

def entryDerivativePolynomial (p : Space d) : ℝ[X] :=
  X^2*(X^2-1)*((S.rateOperator p).toLinearMap.charpoly.comp (X^2))

theorem entryDerivativePolynomial_mul_X (p : Space d) :
    S.entryDerivativePolynomial p*X=S.rulingPolynomial p := by
  dsimp only [entryDerivativePolynomial,rulingPolynomial]; ring

theorem rulingPolynomial_monic (p : Space d) : (S.rulingPolynomial p).Monic := by
  have h : (X^2-1 : ℝ[X]).Monic := by simpa using monic_X_pow_sub_C (R := ℝ) (1:ℝ) (by decide : 2≠0)
  exact ((monic_X_pow 3).mul h).mul ((S.rateOperator p).toLinearMap.charpoly_monic.comp (monic_X_pow 2) (by simp))

theorem rulingPolynomial_degree (p : Space d) : (S.rulingPolynomial p).natDegree=2*d+5 := by
  have ht : (X^2-1 : ℝ[X]).natDegree=2 := by simpa using natDegree_X_pow_sub_C (R := ℝ) (n := 2) (r := 1)
  have hn : (X^2-1 : ℝ[X])≠0 := fun hz ↦ by simp [hz] at ht
  have hpoly := (S.rateOperator p).toLinearMap.charpoly_monic.ne_zero
  have hcomp : ((S.rateOperator p).toLinearMap.charpoly.comp (X^2)).Monic :=
    (S.rateOperator p).toLinearMap.charpoly_monic.comp (monic_X_pow 2) (by simp)
  rw [rulingPolynomial,natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hn) hcomp.ne_zero,
    natDegree_mul (pow_ne_zero _ X_ne_zero) hn,ht,natDegree_X_pow,natDegree_comp,natDegree_X_pow,
    LinearMap.charpoly_natDegree]
  simp [Space]
  <;> omega

namespace RulingFrame
variable {S : LiftedSection d} {p : Space d} {ι : Type*} [Fintype ι] [DecidableEq ι] (F : RulingFrame S p ι)

theorem derivative_factors (hp : p ∈ S.domain) :
    S.entryDerivativePolynomial p=X^2*(X^2-1)*∏ i, (X^2-C (F.exponentSquare i)) := by
  simp only [entryDerivativePolynomial,F.charpoly_rates hp,Polynomial.prod_comp,sub_comp,X_comp,C_comp]

theorem tilt_dvd (hp : p ∈ S.domain) {i : ι} (hi : i≠F.axial) :
    tiltPolynomial (1-2*F.value i) ∣ S.entryDerivativePolynomial p := by
  rw [tiltPolynomial,F.derivative_factors hp]
  apply mul_dvd_mul_left
  have h := Finset.dvd_prod_of_mem (fun j ↦ (X^2-C (F.exponentSquare j) : ℝ[X])) (Finset.mem_univ i)
  simpa only [exponentSquare,if_neg hi] using h

private theorem splits_quadratic {a : ℝ} (ha : 0≤ a) : (X^2-C a : ℝ[X]).Splits := by
  let r := Real.sqrt a
  have he : C a=(C r)^2 := by rw [← map_pow,Real.sq_sqrt ha]
  rw [he,show X^2-(C r)^2=(X-C r)*(X-C (-r)) by rw [map_neg]; ring]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

include F in
theorem rulingPolynomial_splits (hp : p ∈ S.domain) : (S.rulingPolynomial p).Splits := by
  rw [← S.entryDerivativePolynomial_mul_X,F.derivative_factors hp]
  have h₁ : (X^2-1 : ℝ[X]).Splits := by simpa using splits_quadratic (by norm_num : (0:ℝ)≤1)
  exact ((((Splits.X (R := ℝ)).pow 2).mul h₁).mul (Splits.prod (fun i _ ↦ splits_quadratic (F.exponentSquare_pos i).le))).mul Splits.X

end RulingFrame
end LiftedSection
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open Endpoint Quartic
variable {d : ℕ}

def entryFunctional (x y z : (Space d)) : Cubic d →L[ℝ] ℝ :=
  (innerSL ℝ z).comp ((ContinuousLinearMap.apply ℝ (Space d) y).comp
    ((ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) x).comp (cubicSubspace d).subtypeL))

theorem entryFunctional_eq (x y z : (Space d)) (A : Cubic d) : entryFunctional x y z A=cubicEntry A x y z := by
  change ⟪z,K A x y⟫_ℝ =⟪K A x y,z⟫_ℝ
  exact real_inner_comm _ _

theorem cubic_zero_of_frame {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℝ (Space d)) {A : Cubic d}
    (h : ∀ i j k, entryFunctional (B i) (B j) (B k) A=0) : A=0 := by
  have he (i : ι) : A.val (B i)=0 := operator_zero_of_entries B (fun k j ↦ h i j k)
  apply Subtype.ext
  ext x : 1
  change A.val x=0
  rw [← B.sum_repr' x,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,he]
  ext v : 1
  change ⟪B i,x⟫_ℝ • (0:(Space d))=0
  exact smul_zero _

theorem solvesOn_of_separating {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    {W : Set ℝ} {f : ℝ → V} {A : ℝ[X]} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (L : ι → V →L[ℝ] ℝ)
    (hsep : ∀ v, (∀ i, L i v=0) → v=0) (h : ∀ i, SolvesOn hW A (L i ∘ f)) : SolvesOn hW A f := by
  apply (solvesOn_iff_sum hf (Nat.lt_succ_self _)).mpr
  intro t ht
  apply hsep
  intro i
  have h' := (solvesOn_iff_sum (h i).smooth (Nat.lt_succ_self _)).mp (h i) t ht
  have he (n : ℕ) : iteratedDeriv n (L i ∘ f) t=L i (iteratedDeriv n f t) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,(L i).iteratedFDeriv_comp_left (hf.contDiffAt (hW.mem_nhds ht)) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)]
    rfl
  simpa only [map_sum,map_smul,he] using h'

theorem LiftedSection.tensor_ruling_ode [ScalarJetAmplitude] (S : LiftedSection d) {p : (Space d)} (hp : p ∈ S.domain)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q)) :
    (S.rulingPolynomial p).Splits ∧ ∃ W : Set ℝ, ∃ hW : IsOpen W, 0 ∈ W ∧
      SolvesOn hW (S.rulingPolynomial p) (fun t ↦ S.field (p+t • S.axialDirection p)) := by
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp (hm p hp)
  let ι := Unit ⊕ Fin n
  let u := S.axialDirection p
  let line := fun t : ℝ ↦ p+t • u
  obtain ⟨U,hU,h₁,hr⟩ := S.ruling_responses hp hm hc
  obtain ⟨V,hV,h₂,hj⟩ := S.line_recovery hp hm
  obtain ⟨Z,hZ,h₃,hz⟩ := S.local_normalized_line hp hm
  let W := (U ∩ V) ∩ Z
  have hW : IsOpen W := (hU.inter hV).inter hZ
  have hC : ContDiffOn ℝ ∞ (fun t ↦ S.field (line t)) W :=
    S.smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (fun t ht ↦ (hz t ht.2).1)
  refine ⟨F.rulingPolynomial_splits hp,W,hW,⟨⟨h₁,h₂⟩,h₃⟩,?_⟩
  let A := S.entryDerivativePolynomial p
  let φ := fun i j k : ι ↦ lineEntry S.field p u (F.basis i) (F.basis j) (F.basis k)
  let P := fun i j k : ι ↦ tiltSource S.field p u (F.basis i) (F.basis j) (F.basis k)
  have hP (i j k : ι) (hne : j≠F.axial) : SolvesOn hW A (P i j k) := by
    have H := hr (F.basis i) (F.basis j) (F.basis k) _ _ (F.eigen j) (F.eigen k)
    exact ((H.solves_tilt hU).of_dvd (F.tilt_dvd hp hne)).mono hW (fun _ ht ↦ ht.1.1)
  have hφ (i j k : ι) : SolvesOn hW (S.rulingPolynomial p) (φ i j k) := by
    let L := entryFunctional (F.basis i) (F.basis j) (F.basis k)
    have eφ : φ i j k=L ∘ (fun t ↦ S.field (line t)) := funext fun t ↦ (entryFunctional_eq _ _ _ _).symm
    have hsm : ContDiffOn ℝ ∞ (φ i j k) W := eφ ▸ L.contDiff.comp_contDiffOn hC
    rw [← S.entryDerivativePolynomial_mul_X]
    apply SolvesOn.integrate hsm
    by_cases hav : i=F.axial ∨ j=F.axial ∨ k=F.axial
    · apply (solvesOn_zero hW A).congr
      intro t ht
      obtain ⟨hdom,hu,_⟩ := hz t ht.2
      have hder := (hasDerivAt_lineEntry S.isOpen S.smooth p u (F.basis i) (F.basis j) (F.basis k) t hdom).deriv
      change 0=deriv (lineEntry S.field p u (F.basis i) (F.basis j) (F.basis k)) t
      rw [hder]
      let J := fderiv ℝ S.field (line t)
      have hrule := (S.normalized_line_data hdom hm).2.2
      rw [hu] at hrule
      have hex : F.basis F.axial=S.a p • u := by
        rw [F.axis_eq]
        change S.axis p=S.a p • ((S.a p)⁻¹ • S.axis p)
        have ha : S.a p≠0 := (S.positive p hp).ne'
        rw [smul_smul,mul_inv_cancel₀ ha,one_smul]
      have zero (v w : (Space d)) : jetEntry J u (F.basis F.axial) v w=0 := by
        simp only [jetEntry,cubicEntry,hex,K_smul_left,show ∀ v, K (J u) u v=0 from hrule,smul_zero,inner_zero_left]
      change 0=jetEntry J u _ _ _
      rcases hav with hi|hj|hk
      · rw [hi,zero]
      · rw [jetEntry_swap₁ J u (F.basis i),hj,zero]
      · rw [jetEntry_swap₂ J u (F.basis i),jetEntry_swap₁ J u (F.basis i),hk,zero]
    · have hi : i≠F.axial := fun e ↦ hav (Or.inl e)
      have hj' : j≠F.axial := fun e ↦ hav (Or.inr (Or.inl e))
      have hk : k≠F.axial := fun e ↦ hav (Or.inr (Or.inr e))
      let a := F.value i
      let b := F.value j
      let c := F.value k
      let D := 3*(5-2*(a+b+c))
      let r := 20*a-2*b-2*c-4
      let s := 20*b-2*c-2*a-4
      let v := 20*c-2*a-2*b-4
      have hD : 0< D := by dsimp [D,a,b,c]; linarith [(F.bounds i hi).2,(F.bounds j hj').2,(F.bounds k hk).2]
      apply ((((hP i j k hj').smul r).add ((hP j k i hk).smul s)).add ((hP k i j hi).smul v)).smul (-(D⁻¹)) |>.congr
      intro t ht
      have h := hj t ht.1.2 (F.basis i) (F.basis j) (F.basis k) _ _ _ (F.eigen i) (F.eigen j) (F.eigen k)
      change D*deriv (φ i j k) t+r*P i j k t+s*P j k i t+v*P k i j t=0 at h
      change -(D⁻¹)*(r*P i j k t+s*P j k i t+v*P k i j t)=deriv (φ i j k) t
      field_simp [hD.ne']
      linarith only [h]
  let L := fun a : ι × ι × ι ↦ entryFunctional (F.basis a.1) (F.basis a.2.1) (F.basis a.2.2)
  apply solvesOn_of_separating hW hC L (fun v hv ↦ cubic_zero_of_frame F.basis (fun i j k ↦ hv (i,j,k)))
  intro i
  apply (hφ i.1 i.2.1 i.2.2).congr
  exact fun _ _ ↦ (entryFunctional_eq _ _ _ _).symm

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Endpoint
namespace Endpoint
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem analytic_companion : ContDiff ℝ ω (companion (n := n) (V := V)) := by
  let L : Fin (n+1) → ((JetState n V) →L[ℝ] (JetState n V)) := fun j : Fin (n+1) ↦ ContinuousLinearMap.pi (Fin.lastCases
    (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ V) j)) (fun _ : Fin n ↦ (0 : (JetState n V) →L[ℝ] V)))
  have he : companion (V := V) = fun c : Fin (n+1) → ℝ ↦ companion (fun _ ↦ (0:ℝ))+∑ j, c j • L j := by
    funext c
    ext v : 1
    funext i
    induction i using Fin.lastCases with
    | cast i =>
      simp only [companion,L,add_apply,sum_apply,smul_apply,ContinuousLinearMap.pi_apply,Fin.lastCases_castSucc,
        ContinuousLinearMap.proj_apply,Pi.smul_apply,Pi.add_apply,Finset.sum_apply,zero_apply,smul_zero,Finset.sum_const_zero,add_zero]
    | last =>
      simp only [companion,L,add_apply,sum_apply,smul_apply,ContinuousLinearMap.pi_apply,Fin.lastCases_last,
        ContinuousLinearMap.proj_apply,Pi.smul_apply,Pi.add_apply,Finset.sum_apply,zero_smul,Finset.sum_const_zero,neg_zero,zero_add,neg_apply,zero_apply,smul_neg,Finset.sum_neg_distrib]
  rw [he]
  apply contDiff_const.add
  exact ContDiff.sum fun i _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ ℝ) i).contDiff.smul (contDiff_const (c := L i))

variable [CompleteSpace V]

theorem analytic_companionSolution : ContDiff ℝ ω
    (fun q : ((Fin (n+1) → ℝ) × (JetState n V)) × ℝ ↦ companionSolution q.1.1 q.1.2 q.2) := by
  have hE : ContDiff ℝ ω (NormedSpace.exp : ((JetState n V) →L[ℝ] (JetState n V)) → ((JetState n V) →L[ℝ] (JetState n V))) :=
    contDiff_omega_iff_analyticOnNhd.mpr fun x _ ↦ NormedSpace.exp_analytic (𝕂 := ℝ) x
  have hA : ContDiff ℝ ω (fun q : ((Fin (n+1) → ℝ) × (JetState n V)) × ℝ ↦ q.2 • (companion q.1.1 : (JetState n V) →L[ℝ] (JetState n V))) :=
    contDiff_snd.smul (analytic_companion.comp (contDiff_fst.comp contDiff_fst))
  have h := (hE.comp hA).clm_apply (contDiff_snd.comp contDiff_fst)
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) ↦ V) 0).contDiff.comp h

end Endpoint

namespace LiftedSection
variable {d : ℕ}
variable (S : LiftedSection d)

instance cubicCompleteSpace (d : ℕ) : CompleteSpace (Cubic d) := by
  haveI : FiniteDimensional ℝ (Space d →L[ℝ] Space d) := ContinuousLinearMap.finiteDimensional
  haveI : FiniteDimensional ℝ (Space d →L[ℝ] Space d →L[ℝ] Space d) := ContinuousLinearMap.finiteDimensional
  haveI : FiniteDimensional ℝ (Cubic d) := FiniteDimensional.finiteDimensional_submodule (K := ℝ) (V := Space d →L[ℝ] Space d →L[ℝ] Space d) (cubicSubspace d)
  exact FiniteDimensional.complete ℝ (Cubic d)

def continuedField (p : (Space d)) (s : ℝ) : Cubic d := companionSolution (n := 2*d+4)
  (fun j ↦ (S.rulingPolynomial p).coeff j) (lineJet (fun t ↦ S.field (p+t • S.axialDirection p)) 0) s

theorem smooth_axialDirection : ContDiffOn ℝ ∞ S.axialDirection S.domain :=
  ((contDiffOn_sectionValue S.smooth S.smoothAxis).inv (fun p hp ↦ (S.positive p hp).ne')).smul S.smoothAxis

def continuedFamily : AnalyticLineFamily S.domain S.continuedField where
  Parameter := (Fin (2*d+4+1) → ℝ) × JetState (2*d+4) (Cubic d)
  parameter := fun p ↦ ((fun j ↦ (S.rulingPolynomial p).coeff j),lineJet (fun t ↦ S.field (p+t • S.axialDirection p)) 0)
  smooth := (contDiffOn_pi.mpr (fun j : Fin (2*d+4+1) ↦ S.smooth_rulingPolynomial_coeff j.val)).prodMk
    (smooth_line_initial_jet S.isOpen S.smooth S.smooth_axialDirection (2*d+4))
  evaluate := fun q ↦ companionSolution q.1.1 q.1.2 q.2
  analytic := analytic_companionSolution
  equals _ _ _ := rfl

theorem continuedField_germ [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (hm : ∀ q ∈ S.domain, S.Maximizes q)
    (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q)) :
    ∀ᶠ s in 𝓝 (0:ℝ), S.continuedField p s=S.field (p+s • S.axialDirection p) := by
  obtain ⟨_,W,hW,h₀,H⟩ := S.tensor_ruling_ode hp hm hc
  exact (H.eventually_companionSolution h₀ (S.rulingPolynomial_monic p) (S.rulingPolynomial_degree p)).mono (fun _ he ↦ he.symm)

end LiftedSection
end EuclideanMidpointRigidity

end
end

section

open Set Topology
namespace EuclideanMidpointRigidity

theorem exists_subpatch_of_locallyClosed_cover {X ι : Type*} [TopologicalSpace X]
    [BaireSpace X] [Countable ι] {W : Set X} (hW : IsOpen W) (hn : W.Nonempty)
    (T : ι → Set X) (hT : ∀ i, IsLocallyClosed (T i)) (hcover : W ⊆ ⋃ i, T i) :
    ∃ (i : ι) (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ V ⊆ T i := by
  let _ : BaireSpace W := hW.baireSpace
  let _ : Nonempty W := hn.to_subtype
  let F := fun i ↦ ((↑) : W → X) ⁻¹' closure (T i)
  have hF (i : ι) : IsClosed (F i) := isClosed_closure.preimage continuous_subtype_val
  have hc : ⋃ i, F i=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover x.property)
    exact mem_iUnion.mpr ⟨i,subset_closure hi⟩
  obtain ⟨i,hi⟩ := nonempty_interior_of_iUnion_of_closed hF hc
  let U := ((↑) : W → X) '' interior (F i)
  have hU : IsOpen U := hW.isOpenMap_subtype_val _ isOpen_interior
  have hUW : U ⊆ W := by rintro x ⟨w,_,rfl⟩; exact w.property
  have hUF : U ⊆ closure (T i) := by
    rintro _ ⟨w,hw,rfl⟩
    exact (show w ∈ F i from interior_subset hw)
  obtain ⟨x,hx⟩ := hi.image ((↑) : W → X)
  obtain ⟨y,hy,ht⟩ := mem_closure_iff.mp (hUF hx) U hU hx
  refine ⟨i,U ∩ coborder (T i),hU.inter (hT i).isOpen_coborder,
    ⟨y,hy,subset_coborder ht⟩,fun _ h ↦ hUW h.1,?_⟩
  intro w hw
  by_contra hn
  exact hw.2 ⟨hUF hw.1, hn⟩

end EuclideanMidpointRigidity

end

section

noncomputable section
open Set Filter Metric
open scoped Topology
namespace EuclideanMidpointRigidity

theorem uniform_line_germ_subpatch {Y Z : Type*} [TopologicalSpace Y] [BaireSpace Y] [TopologicalSpace Z] [T2Space Z]
    {W : Set Y} (hW : IsOpen W) (hn : W.Nonempty) {δ : ℝ} (hδ : 0<δ) (f g : Y → ℝ → Z)
    (hf : ∀ s ∈ ball (0:ℝ) δ, ContinuousOn (fun y ↦ f y s) W)
    (hg : ∀ s ∈ ball (0:ℝ) δ, ContinuousOn (fun y ↦ g y s) W)
    (he : ∀ y ∈ W, f y =ᶠ[𝓝 (0:ℝ)] g y) :
    ∃ (U : Set Y) (r : ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ 0< r ∧ r≤δ ∧
      ∀ y ∈ U, ∀ s ∈ ball (0:ℝ) r, f y s=g y s := by
  let _ : BaireSpace W := hW.baireSpace
  let _ : Nonempty W := hn.to_subtype
  let r := fun n : ℕ ↦ min δ (1/(n+1:ℝ))
  let T := fun n : ℕ ↦ {y : W | ∀ s ∈ ball (0:ℝ) (r n), f y.val s=g y.val s}
  have hT (n : ℕ) : IsClosed (T n) := by
    have e : T n=⋂ s : ball (0:ℝ) (r n), {y : W | f y.val s.val=g y.val s.val} := by ext y; simp [T]
    rw [e]
    apply isClosed_iInter
    intro s
    have hs : s.val ∈ ball (0:ℝ) δ := ball_subset_ball (min_le_left _ _) s.property
    exact isClosed_eq (continuousOn_iff_continuous_restrict.mp (hf _ hs)) (continuousOn_iff_continuous_restrict.mp (hg _ hs))
  have hall : ⋃ n, T n=univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨ρ,hρ,hr⟩ := Metric.mem_nhds_iff.mp (he y.val y.property)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hρ
    exact mem_iUnion.mpr ⟨n,fun _ hs ↦ hr ((ball_subset_ball (le_trans (min_le_right _ _) hn.le)) hs)⟩
  obtain ⟨n,hi⟩ := nonempty_interior_of_iUnion_of_closed hT hall
  let U := ((↑) : W → Y) '' interior (T n)
  have hUW : U ⊆ W := by rintro _ ⟨x,_,rfl⟩; exact x.property
  refine ⟨U,r n,hW.isOpenMap_subtype_val _ isOpen_interior,hi.image _,hUW,lt_min hδ (by positivity),min_le_left _ _,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact interior_subset hy

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ}

structure RulingStrip (S : LiftedSection d) (U : Set (Space d)) (r : ℝ) : Prop where
  isOpen : IsOpen U
  inside : U ⊆ S.domain
  positive : 0< r
  maps : ∀ y ∈ U, ∀ s ∈ ball (0:ℝ) r, y+s • S.axialDirection y ∈ S.domain
  agrees : ∀ y ∈ U, ∀ s ∈ ball (0:ℝ) r, S.continuedField y s=S.field (y+s • S.axialDirection y)

theorem exists_ruling_strip [ScalarJetAmplitude] (S : LiftedSection d) {U : Set (Space d)} (hU : IsOpen U) (hn : U.Nonempty) (hUS : U ⊆ S.domain)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q)) :
    ∃ V r, V.Nonempty ∧ V ⊆ U ∧ RulingStrip S V r := by
  obtain ⟨p,hp⟩ := hn
  let L := fun q : (Space d) × ℝ ↦ q.1+q.2 • S.axialDirection q.1
  have hdir : ContinuousAt S.axialDirection p := (S.smooth_axialDirection.contDiffAt (S.isOpen.mem_nhds (hUS hp))).continuousAt
  have hu : ContinuousAt (fun q : (Space d) × ℝ ↦ S.axialDirection q.1) (p,0) := by
    change ContinuousAt (S.axialDirection ∘ (Prod.fst : (Space d) × ℝ → (Space d))) (p,(0:ℝ))
    exact ContinuousAt.comp (g := S.axialDirection) (f := Prod.fst) (x := (p,(0:ℝ))) hdir continuousAt_fst
  have hL : ContinuousAt L (p,0) := continuousAt_fst.add (continuousAt_snd.smul hu)
  have hb : L ⁻¹' S.domain ∈ 𝓝 (p,(0:ℝ)) := hL (S.isOpen.mem_nhds (by simpa only [L,zero_smul,add_zero] using hUS hp))
  obtain ⟨M,hM,N,hN,hMN⟩ := mem_nhds_prod_iff.mp hb
  obtain ⟨W,hWM,hW,hpW⟩ := _root_.mem_nhds_iff.mp (inter_mem hM (hU.mem_nhds hp))
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.mp hN
  have hWU : W ⊆ U := fun _ hw ↦ (hWM hw).2
  have maps (s : ℝ) (hs : s ∈ ball (0:ℝ) δ) (y : (Space d)) (hy : y ∈ W) :
      y+s • S.axialDirection y ∈ S.domain := hMN (show (y,s) ∈ M ×ˢ N from ⟨(hWM hy).1,hδN hs⟩)
  have hf (s : ℝ) : ContinuousOn (fun y ↦ S.continuedField y s) W := (S.continuedFamily.smooth_space s).continuousOn.mono (hWU.trans hUS)
  have hg (s : ℝ) (hs : s ∈ ball (0:ℝ) δ) : ContinuousOn (fun y ↦ S.field (y+s • S.axialDirection y)) W :=
    S.smooth.continuousOn.comp (continuousOn_id.add ((continuousOn_const (c := s)).smul (S.smooth_axialDirection.continuousOn.mono (hWU.trans hUS)))) (maps s hs)
  obtain ⟨V,r,hV,hnV,hVW,hr,hrδ,he⟩ := uniform_line_germ_subpatch hW ⟨p,hpW⟩ hδ _ _
    (fun s _ ↦ hf s) hg (fun y hy ↦ S.continuedField_germ (hUS (hWU hy)) hm hc)
  exact ⟨V,r,hnV,hVW.trans hWU,⟨hV,(hVW.trans hWU).trans hUS,hr,
    fun y hy s hs ↦ maps s (ball_subset_ball hrδ hs) y (hVW hy),he⟩⟩

theorem RulingStrip.translate [ScalarJetAmplitude] {S : LiftedSection d} {U : Set (Space d)} {r : ℝ} (R : RulingStrip S U r)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) {p : Space d} (hp : p ∈ U) :
    ∀ᶠ h in 𝓝 (0:ℝ), p+h • S.axialDirection p ∈ U ∧ ∀ t : ℝ,
      S.continuedField (p+h • S.axialDirection p) t=S.continuedField p (h+t) := by
  let u := S.axialDirection p
  obtain ⟨W,hW,h₀,hdata⟩ := S.local_normalized_line (R.inside hp) hm
  have hline : Continuous (fun h : ℝ ↦ p+h • u) := continuous_const.add (continuous_id.smul continuous_const)
  have near : ∀ᶠ h in 𝓝 (0:ℝ), p+h • u ∈ U := hline.continuousAt (R.isOpen.mem_nhds (by simpa using hp : p+(0:ℝ) • u ∈ U))
  filter_upwards [hW.mem_nhds h₀,ball_mem_nhds (0:ℝ) R.positive,near] with h hw hsmall hU
  refine ⟨hU,?_⟩
  let q := p+h • u
  have hu : S.axialDirection q=u := (hdata h hw).2.1
  have hs : ∀ᶠ s in 𝓝 (0:ℝ), h+s ∈ ball (0:ℝ) r :=
    (continuous_const.add continuous_id).continuousAt (isOpen_ball.mem_nhds (by simpa using hsmall : h+0 ∈ ball (0:ℝ) r))
  have he : S.continuedField q=ᶠ[𝓝 (0:ℝ)] (fun s ↦ S.continuedField p (h+s)) := by
    filter_upwards [hs,ball_mem_nhds (0:ℝ) R.positive] with s h₁ h₂
    rw [R.agrees q hU s h₂,R.agrees p hp (h+s) h₁,hu,add_smul]
    simp only [q,u,add_assoc]
  have e := (S.continuedFamily.analytic_time (R.inside hU)).analyticOnNhd.eq_of_eventuallyEq
    ((S.continuedFamily.analytic_time (R.inside hp)).comp (contDiff_const.add contDiff_id)).analyticOnNhd he
  exact fun t ↦ congrFun e t

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology Matrix.Norms.Elementwise
namespace EuclideanMidpointRigidity.JacobianPencil
variable {d : ℕ}
abbrev coordinateBasis (d : ℕ) := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis

def matrixEquiv (d : ℕ) : (Matrix (Fin d) (Fin d) ℝ) ≃ₗ[ℝ] (Space d →L[ℝ] Space d) :=
  (Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis).trans LinearMap.toContinuousLinearMap

def fromMatrix (d : ℕ) : (Matrix (Fin d) (Fin d) ℝ) →L[ℝ] (Space d →L[ℝ] Space d) :=
  LinearMap.toContinuousLinearMap (matrixEquiv d).toLinearMap

def toMatrix (d : ℕ) : (Space d →L[ℝ] Space d) →L[ℝ] (Matrix (Fin d) (Fin d) ℝ) := by
  have : FiniteDimensional ℝ (Space d →L[ℝ] Space d) := ContinuousLinearMap.finiteDimensional
  exact LinearMap.toContinuousLinearMap (matrixEquiv d).symm.toLinearMap

theorem toMatrix_eq (L : (Space d) →L[ℝ] (Space d)) : toMatrix d L=LinearMap.toMatrix (coordinateBasis d) (coordinateBasis d) L.toLinearMap := rfl

def entry (i j : Fin d) : (Matrix (Fin d) (Fin d) ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun m ↦ m i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem analytic_det : ContDiff ℝ ω (fun m : (Matrix (Fin d) (Fin d) ℝ) ↦ Matrix.det m) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  exact contDiff_prod fun i _ ↦ (entry (σ i) i).contDiff

theorem analytic_adjugate : ContDiff ℝ ω (fun m : (Matrix (Fin d) (Fin d) ℝ) ↦ (Matrix.adjugate m : (Matrix (Fin d) (Fin d) ℝ))) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp_rw [Matrix.adjugate_apply]
  apply analytic_det.comp
  apply contDiff_pi.mpr
  intro k
  apply contDiff_pi.mpr
  intro l
  by_cases h : k=j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne h]
    exact (entry k l).contDiff

def jacobian (u : (Space d) → (Space d)) (p : (Space d)) (t : ℝ) : (Space d) →L[ℝ] (Space d) := ContinuousLinearMap.id ℝ (Space d)+t • fderiv ℝ u p
def determinant (u : (Space d) → (Space d)) (p : (Space d)) (t : ℝ) : ℝ := Matrix.det (toMatrix d (jacobian u p t))
def adjugate (u : (Space d) → (Space d)) (p : (Space d)) (t : ℝ) : (Space d) →L[ℝ] (Space d) := fromMatrix d (Matrix.adjugate (toMatrix d (jacobian u p t)))

def jacobianFamily {W : Set (Space d)} (hW : IsOpen W) {u : (Space d) → (Space d)} (hu : ContDiffOn ℝ ∞ u W) : AnalyticLineFamily W (jacobian u) :=
  ((AnalyticLineFamily.spatial (hu.fderiv_of_isOpen hW (by simp))).prod (AnalyticLineFamily.time W)).map
    (fun q ↦ ContinuousLinearMap.id ℝ (Space d)+q.2 • q.1) (contDiff_const.add (contDiff_snd.smul contDiff_fst))

def determinantFamily {W : Set (Space d)} (hW : IsOpen W) {u : (Space d) → (Space d)} (hu : ContDiffOn ℝ ∞ u W) : AnalyticLineFamily W (determinant u) :=
  ((jacobianFamily hW hu).map (toMatrix d) (toMatrix d).contDiff).map _ analytic_det

def adjugateFamily {W : Set (Space d)} (hW : IsOpen W) {u : (Space d) → (Space d)} (hu : ContDiffOn ℝ ∞ u W) : AnalyticLineFamily W (adjugate u) :=
  (((jacobianFamily hW hu).map (toMatrix d) (toMatrix d).contDiff).map _ analytic_adjugate).map (fromMatrix d) (fromMatrix d).contDiff

theorem fromMatrix_apply (m : (Matrix (Fin d) (Fin d) ℝ)) (v : (Space d)) : fromMatrix d m v=Matrix.toLin (coordinateBasis d) (coordinateBasis d) m v := rfl

theorem adjugate_identity (u : (Space d) → (Space d)) (p : (Space d)) (t : ℝ) (v : (Space d)) :
    jacobian u p t (adjugate u p t v)=determinant u p t • v := by
  let J := jacobian u p t
  let m : Matrix (Fin d) (Fin d) ℝ := toMatrix d J
  have hj : Matrix.toLin (coordinateBasis d) (coordinateBasis d) m=J.toLinearMap := by dsimp only [m]; rw [toMatrix_eq,Matrix.toLin_toMatrix]
  change J (fromMatrix d m.adjugate v)=m.det • v
  rw [fromMatrix_apply]
  calc
    _ = Matrix.toLin (coordinateBasis d) (coordinateBasis d) m (Matrix.toLin (coordinateBasis d) (coordinateBasis d) m.adjugate v) := by rw [hj]; rfl
    _ = Matrix.toLin (coordinateBasis d) (coordinateBasis d) (m*m.adjugate) v := by rw [Matrix.toLin_mul (coordinateBasis d) (coordinateBasis d) (coordinateBasis d)]; rfl
    _ = m.det • v := by rw [Matrix.mul_adjugate,map_smul,LinearMap.smul_apply,Matrix.toLin_one,LinearMap.id_apply]

theorem hasFDerivAt_chart {W : Set (Space d)} (hW : IsOpen W) {u : (Space d) → (Space d)} (hu : ContDiffOn ℝ ∞ u W) {p : (Space d)} (hp : p ∈ W) (t : ℝ) :
    HasFDerivAt (fun y ↦ y+t • u y) (jacobian u p t) p :=
  (hasFDerivAt_id p).add (((hu.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.const_smul t)

theorem determinant_zero_time (u : (Space d) → (Space d)) (p : (Space d)) : determinant u p 0=1 := by
  have he : jacobian u p 0=ContinuousLinearMap.id ℝ (Space d) := by
    ext v : 1
    change v+(0:ℝ) • (fderiv ℝ u p v)=v
    rw [zero_smul,add_zero]
  rw [determinant,he,toMatrix_eq]
  change Matrix.det (LinearMap.toMatrix (coordinateBasis d) (coordinateBasis d) LinearMap.id)=1
  rw [LinearMap.toMatrix_id,Matrix.det_one]

theorem regular {u : (Space d) → (Space d)} {p : (Space d)} {t : ℝ} (h : determinant u p t≠0) : (jacobian u p t).IsInvertible := by
  let J := jacobian u p t
  have hd : J.det≠0 := by simpa only [determinant,toMatrix_eq,LinearMap.det_toMatrix] using h
  exact ⟨J.toContinuousLinearEquivOfDetNeZero hd,J.coe_toContinuousLinearEquivOfDetNeZero hd⟩

theorem determinant_polynomial (u : (Space d) → (Space d)) (p : (Space d)) :
    ∃ P : ℝ[X], P.eval 0=1 ∧ ∀ t, P.eval t=determinant u p t := by
  let N : Matrix (Fin d) (Fin d) ℝ := toMatrix d (fderiv ℝ u p)
  let m : Matrix (Fin d) (Fin d) ℝ[X] := fun i j ↦ C ((1 : Matrix (Fin d) (Fin d) ℝ) i j)+X*C (N i j)
  have he (t : ℝ) : m.map (evalRingHom t)=toMatrix d (jacobian u p t) := by
    rw [jacobian,map_add,map_smul]
    have hid : toMatrix d (ContinuousLinearMap.id ℝ (Space d))=(1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [toMatrix_eq]; exact LinearMap.toMatrix_id (coordinateBasis d)
    rw [hid]
    ext i j
    change (C ((1 : (Matrix (Fin d) (Fin d) ℝ)) i j)+X*C (N i j)).eval t=(1 : (Matrix (Fin d) (Fin d) ℝ)) i j+t*(N i j)
    simp only [eval_add,eval_C,eval_mul,eval_X]
  have hs (t : ℝ) : m.det.eval t=determinant u p t := by
    change (evalRingHom t) m.det=_
    rw [RingHom.map_det,show (evalRingHom t).mapMatrix m=m.map (evalRingHom t) from rfl,he]; rfl
  exact ⟨m.det,(hs 0).trans (determinant_zero_time u p),hs⟩

end EuclideanMidpointRigidity.JacobianPencil

end
end

section

noncomputable section
open Set
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.AnalyticLineFamily
variable {Y V Z T : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {W : Set Y}

def add {f g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t+g y t) :=
  (F.prod G).map _ (contDiff_fst.add contDiff_snd)

def sub {f g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t-g y t) :=
  (F.prod G).map _ (contDiff_fst.sub contDiff_snd)

def smul {a : Y → ℝ → ℝ} {f : Y → ℝ → V} (A : AnalyticLineFamily W a) (F : AnalyticLineFamily W f) :
    AnalyticLineFamily W (fun y t ↦ a y t • f y t) :=
  (A.prod F).map _ (contDiff_fst.smul contDiff_snd)

def pow {a : Y → ℝ → ℝ} (A : AnalyticLineFamily W a) (n : ℕ) :
    AnalyticLineFamily W (fun y t ↦ (a y t)^n) := A.map _ (contDiff_id.pow n)

def linear {f : Y → ℝ → V} (F : AnalyticLineFamily W f) (L : V →L[ℝ] Z) :
    AnalyticLineFamily W (fun y t ↦ L (f y t)) := F.map L L.contDiff

def applyCLM {f : Y → ℝ → (V →L[ℝ] Z)} {g : Y → ℝ → V} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ f y t (g y t)) := (F.prod G).map _ (contDiff_fst.clm_apply contDiff_snd)

def composeCLM {f : Y → ℝ → (V →L[ℝ] Z)} {g : Y → ℝ → (T →L[ℝ] V)} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ (f y t).comp (g y t)) := (F.prod G).map _ (contDiff_fst.clm_comp contDiff_snd)

def smulRight {f : Y → ℝ → (V →L[ℝ] ℝ)} {g : Y → ℝ → Z} (F : AnalyticLineFamily W f) (G : AnalyticLineFamily W g) :
    AnalyticLineFamily W (fun y t ↦ (f y t).smulRight (g y t)) := (F.prod G).map _ (contDiff_fst.smulRight contDiff_snd)

end EuclideanMidpointRigidity.AnalyticLineFamily

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E V Z T H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup H] [NormedSpace ℝ H]

structure LineChart (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  domain : Set E
  isOpen : IsOpen domain
  position : ℝ → E → E
  jacobian : E → ℝ → (E →L[ℝ] E)
  hasJacobian : ∀ p ∈ domain, ∀ t, HasFDerivAt (position t) (jacobian p t) p
  determinant : E → ℝ → ℝ
  detFamily : AnalyticLineFamily domain determinant
  adjugate : E → ℝ → (E →L[ℝ] E)
  adjFamily : AnalyticLineFamily domain adjugate
  adjIdentity : ∀ y ∈ domain, ∀ t v, jacobian y t (adjugate y t v)=determinant y t • v
  field : E → ℝ → V
  fieldFamily : AnalyticLineFamily domain field

structure ClearedExpression (A : LineChart E V) (expr : (E → V) → E → Z) where
  weight : ℕ
  numerator : E → ℝ → Z
  family : AnalyticLineFamily A.domain numerator
  smooth : ∀ {Ω : Set E} {G : E → V}, IsOpen Ω → ContDiffOn ℝ ∞ G Ω → ContDiffOn ℝ ∞ (expr G) Ω
  correct : ∀ {Ω : Set E} {G : E → V} {y : E} {t : ℝ}, IsOpen Ω → ContDiffOn ℝ ∞ G Ω → y ∈ A.domain →
    A.position t y ∈ Ω → (fun z ↦ A.field z t) =ᶠ[𝓝 y] (G ∘ A.position t) →
    numerator y t=A.determinant y t^weight • expr G (A.position t y)

namespace ClearedExpression
variable {A : LineChart E V} {f g : (E → V) → E → Z} {v : (E → V) → E → T}

def field (A : LineChart E V) : ClearedExpression A (fun G ↦ G) where
  weight := 0
  numerator := A.field
  family := A.fieldFamily
  smooth _ h := h
  correct _ _ _ _ h := by simpa only [pow_zero,one_smul,Function.comp_apply] using h.eq_of_nhds

def const (A : LineChart E V) (z : Z) : ClearedExpression A (fun _ _ ↦ z) where
  weight := 0
  numerator := fun _ _ ↦ z
  family := AnalyticLineFamily.const _ _
  smooth _ _ := contDiffOn_const
  correct _ _ _ _ _ := by simp

def linear (F : ClearedExpression A f) (L : Z →L[ℝ] H) : ClearedExpression A (fun G x ↦ L (f G x)) where
  weight := F.weight
  numerator := fun y t ↦ L (F.numerator y t)
  family := F.family.linear L
  smooth hΩ hG := L.contDiff.comp_contDiffOn (F.smooth hΩ hG)
  correct hΩ hG hy hx he := by rw [F.correct hΩ hG hy hx he,map_smul]

def bilinear (F : ClearedExpression A f) (G : ClearedExpression A v) (L : Z →L[ℝ] T →L[ℝ] H) :
    ClearedExpression A (fun C x ↦ L (f C x) (v C x)) where
  weight := F.weight+G.weight
  numerator := fun y t ↦ L (F.numerator y t) (G.numerator y t)
  family := (F.family.linear L).applyCLM G.family
  smooth hΩ hC := (L.contDiff.comp_contDiffOn (F.smooth hΩ hC)).clm_apply (G.smooth hΩ hC)
  correct hΩ hC hy hx he := by
    simp only [F.correct hΩ hC hy hx he,G.correct hΩ hC hy hx he,map_smul,smul_apply,smul_smul,pow_add,mul_comm]

def add (F : ClearedExpression A f) (G : ClearedExpression A g) : ClearedExpression A (fun C x ↦ f C x+g C x) where
  weight := F.weight+G.weight
  numerator := fun y t ↦ A.determinant y t^G.weight • F.numerator y t+A.determinant y t^F.weight • G.numerator y t
  family := ((A.detFamily.pow G.weight).smul F.family).add ((A.detFamily.pow F.weight).smul G.family)
  smooth hΩ hC := (F.smooth hΩ hC).add (G.smooth hΩ hC)
  correct hΩ hC hy hx he := by
    rw [F.correct hΩ hC hy hx he,G.correct hΩ hC hy hx he,pow_add,smul_add,smul_smul,smul_smul,mul_comm (_^G.weight) (_^F.weight)]

def applyCLM {L : (E → V) → E → (T →L[ℝ] H)} (F : ClearedExpression A L) (G : ClearedExpression A v) :
    ClearedExpression A (fun C x ↦ L C x (v C x)) := F.bilinear G (ContinuousLinearMap.id ℝ (T →L[ℝ] H))

def scale (F : ClearedExpression A f) (c : ℝ) : ClearedExpression A (fun C x ↦ c • f C x) :=
  F.linear (c • ContinuousLinearMap.id ℝ Z)

def derivative (F : ClearedExpression A f) : ClearedExpression A (fun G x ↦ fderiv ℝ (f G) x) := by
  let M := fun y t ↦ A.determinant y t^F.weight
  let MF := A.detFamily.pow F.weight
  let dM := fun y t ↦ fderiv ℝ (fun z ↦ M z t) y
  let dN := fun y t ↦ fderiv ℝ (fun z ↦ F.numerator z t) y
  let N := fun y t ↦ (M y t • dN y t-(dM y t).smulRight (F.numerator y t)).comp (A.adjugate y t)
  refine ⟨F.weight+(F.weight+1),N,((MF.smul (F.family.spatialDerivative A.isOpen)).sub
    ((MF.spatialDerivative A.isOpen).smulRight F.family)).composeCLM A.adjFamily,
    fun hΩ hG ↦ (F.smooth hΩ hG).fderiv_of_isOpen hΩ (by simp),?_⟩
  intro Ω G y t hΩ hG hy hx he
  have hj := A.hasJacobian y hy t
  have hnear : (fun z ↦ F.numerator z t) =ᶠ[𝓝 y] (fun z ↦ M z t • f G (A.position t z)) := by
    filter_upwards [A.isOpen.mem_nhds hy,hj.continuousAt (hΩ.mem_nhds hx),eventually_eventually_nhds.mpr he] with z hz hv heq
    exact F.correct hΩ hG hz hv heq
  have hM : HasFDerivAt (fun z ↦ M z t) (dM y t) y := (((MF.smooth_space t).contDiffAt (A.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (f G) (fderiv ℝ (f G) (A.position t y)) (A.position t y) := (((F.smooth hΩ hG).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hdn : dN y t=M y t • (fderiv ℝ (f G) (A.position t y)).comp (A.jacobian y t)+(dM y t).smulRight (f G (A.position t y)) :=
    hnear.fderiv_eq.trans ((hM.smul (hf.comp y hj)).fderiv)
  ext b : 1
  change M y t • (dN y t (A.adjugate y t b))-(dM y t (A.adjugate y t b)) • F.numerator y t=_
  rw [hdn,F.correct hΩ hG hy hx he]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,A.adjIdentity y hy,map_smul,smul_add,smul_smul,pow_add,pow_succ,M]
  module

end ClearedExpression
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E V Z T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T]

abbrev Represented (A : LineChart E V) (f : (E → V) → E → Z) := Nonempty (ClearedExpression A f)

namespace Represented
variable {A : LineChart E V} {f g : (E → V) → E → Z}

theorem congr (H : Represented A f) (he : ∀ C x, f C x=g C x) : Represented A g :=
  (show f=g from funext (fun C ↦ funext (he C))) ▸ H

theorem linear (H : Represented A f) (L : Z →L[ℝ] T) : Represented A (fun C x ↦ L (f C x)) :=
  ⟨H.some.linear L⟩

theorem scale (H : Represented A f) (r : ℝ) : Represented A (fun C x ↦ r • f C x) := ⟨H.some.scale r⟩

theorem add (H : Represented A f) (J : Represented A g) : Represented A (fun C x ↦ f C x+g C x) :=
  ⟨H.some.add J.some⟩

theorem sub (H : Represented A f) (J : Represented A g) : Represented A (fun C x ↦ f C x-g C x) :=
  (H.add (J.scale (-1))).congr (by intro C x; simp [sub_eq_add_neg])

theorem applyCLM {L : (E → V) → E → (Z →L[ℝ] T)} (H : Represented A L) (J : Represented A f) :
    Represented A (fun C x ↦ L C x (f C x)) := ⟨H.some.applyCLM J.some⟩

theorem sum {ι : Type*} (s : Finset ι) (f : ι → (E → V) → E → Z) (H : ∀ i, Represented A (f i)) :
    Represented A (fun C x ↦ ∑ i ∈ s, f i C x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (show Represented A (fun _ _ ↦ (0:Z)) from ⟨ClearedExpression.const A 0⟩)
  | insert i s hi ih =>
    exact ((H i).add ih).congr (fun C x ↦ (Finset.sum_insert (f := fun i ↦ f i C x) hi).symm)

theorem jet (A : LineChart E V) (n : ℕ) : Represented A (fun C x ↦ iteratedFDeriv ℝ n C x) := by
  induction n with
  | zero =>
    exact ⟨(ClearedExpression.field A).linear (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩
  | succ n ih =>
    exact ⟨ih.some.derivative.linear (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ E) V).symm.toContinuousLinearEquiv.toContinuousLinearMap⟩

theorem evaluate {n : ℕ} {m : (E → V) → E → SpatialForm T Z n} (H : Represented A m)
    (v : Fin n → (E → V) → E → T) (hv : ∀ i, Represented A (v i)) :
    Represented A (fun C x ↦ m C x (fun i ↦ v i C x)) := by
  induction n with
  | zero =>
    apply (H.linear (continuousMultilinearCurryFin0 ℝ T Z).toContinuousLinearEquiv.toContinuousLinearMap).congr
    intro C x
    change m C x 0=_
    rw [show (0 : Fin 0 → T)=(fun i ↦ v i C x) from Subsingleton.elim _ _]
  | succ n ih =>
    let curry := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) ↦ T) Z).toContinuousLinearEquiv.toContinuousLinearMap
    have h := (H.linear curry).applyCLM (hv 0)
    apply (ih h (fun i ↦ v i.succ) (fun i ↦ hv i.succ)).congr
    intro C x
    change (m C x).curryLeft (v 0 C x) (fun i ↦ v i.succ C x)=_
    rw [ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    exact Fin.cons_self_tail (fun i ↦ v i C x)

theorem symmetricJet (A : LineChart E V) {n : ℕ} (v : Fin n → (E → V) → E → E)
    (hv : ∀ i, Represented A (v i)) :
    Represented A (fun C x ↦ symmetricPart (iteratedFDeriv ℝ n C x) (fun i ↦ v i C x)) := by
  let term := fun (σ : Equiv.Perm (Fin n)) (C : E → V) (x : E) ↦ iteratedFDeriv ℝ n C x (fun i ↦ v (σ i) C x)
  have H (σ : Equiv.Perm (Fin n)) : Represented A (term σ) := (jet A n).evaluate _ (fun i ↦ hv (σ i))
  exact ((sum Finset.univ term H).scale (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹).congr
    (fun C x ↦ (symmetricPart_apply (iteratedFDeriv ℝ n C x) (fun i ↦ v i C x)).symm)

end Represented
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ}

def lineChart (S : LiftedSection d) : LineChart (Space d) (Cubic d) where
  domain := S.domain
  isOpen := S.isOpen
  position := fun t y ↦ y+t • S.axialDirection y
  jacobian := JacobianPencil.jacobian S.axialDirection
  hasJacobian := fun _ hy ↦ JacobianPencil.hasFDerivAt_chart S.isOpen S.smooth_axialDirection hy
  determinant := JacobianPencil.determinant S.axialDirection
  detFamily := JacobianPencil.determinantFamily S.isOpen S.smooth_axialDirection
  adjugate := JacobianPencil.adjugate S.axialDirection
  adjFamily := JacobianPencil.adjugateFamily S.isOpen S.smooth_axialDirection
  adjIdentity := fun y _ ↦ JacobianPencil.adjugate_identity S.axialDirection y
  field := S.continuedField
  fieldFamily := S.continuedFamily

theorem smooth_position (S : LiftedSection d) (t : ℝ) : ContDiffOn ℝ ∞ (S.lineChart.position t) S.domain :=
  contDiffOn_id.add ((contDiffOn_const (c := t)).smul S.smooth_axialDirection)

theorem RulingStrip.extend_expression {S : LiftedSection d} {U : Set (Space d)} {r : ℝ} (R : RulingStrip S U r)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ((Space d) → Cubic d) → (Space d) → Z}
    (F : Represented S.lineChart f) (hz : ∀ q ∈ S.domain, f S.field q=0)
    {Ω : Set (Space d)} {G : (Space d) → Cubic d} {y : (Space d)} {t : ℝ} (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (hy : y ∈ U) (hx : S.lineChart.position t y ∈ Ω) (hd : S.lineChart.determinant y t≠0)
    (he : (fun z ↦ S.continuedField z t) =ᶠ[𝓝 y] (G ∘ S.lineChart.position t)) :
    f G (S.lineChart.position t y)=0 := by
  let N := F.some
  have hzero : N.numerator y =ᶠ[𝓝 (0:ℝ)] (fun _ ↦ 0) := by
    filter_upwards [ball_mem_nhds (0:ℝ) R.positive] with s hs
    have hn : (fun z ↦ S.lineChart.field z s) =ᶠ[𝓝 y] (S.field ∘ S.lineChart.position s) :=
      (show ∀ᶠ z in 𝓝 y, z ∈ U from R.isOpen.mem_nhds hy).mono (fun z h ↦ R.agrees z h s hs)
    have hdom : S.lineChart.position s y ∈ S.domain := R.maps y hy s hs
    rw [N.correct S.isOpen S.smooth (R.inside hy) hdom hn,hz _ hdom,smul_zero]
  have hh := N.family.extend_zero (R.inside hy) hzero t
  rw [N.correct hΩ hG (R.inside hy) hx he] at hh
  exact (smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hd)

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Jet
namespace Represented
variable {d : ℕ}

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem cubicProduct {A : LineChart (Space d) (Cubic d)} {c : (Space d → Cubic d) → Space d → Cubic d}
    {u v : (Space d → Cubic d) → Space d → Space d}
    (hc : Represented A c) (hu : Represented A u) (hv : Represented A v) :
    Represented A (fun G x ↦ K (c G x) (u G x) (v G x)) := by
  let L : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hl : Represented A (fun G x ↦ L (c G x)) := Represented.linear («E» := Space d) (V := Cubic d) (Z := Cubic d) (T := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (A := A) (f := c) hc L
  have h₂ := Represented.applyCLM hl hu
  exact Represented.applyCLM h₂ hv

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem quartic (A : LineChart (Space d) (Cubic d)) (z : (Space d)) :
    Represented A (fun G x ↦ obstruction (G x) (fderiv ℝ G x) z) := by
  let F := ClearedExpression.field A
  have C : Represented A (fun G ↦ G) := ⟨F⟩
  have J : Represented A (fun G x ↦ fderiv ℝ G x) := ⟨F.derivative⟩
  have Z : Represented A (fun _ _ ↦ z) := ⟨ClearedExpression.const A z⟩
  have b := cubicProduct C Z Z
  have j := J.applyCLM Z
  have l := cubicProduct C Z (cubicProduct j Z Z)
  have m := cubicProduct (J.applyCLM b) Z Z
  have r := cubicProduct j Z b
  apply (((l.scale 2).add (m.scale 5)).sub (r.scale 4)).congr
  intro G x
  simp only [obstruction,← Nat.cast_smul_eq_nsmul ℝ]
  norm_num

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem realized (A : LineChart (Space d) (Cubic d)) (z : (Space d)) (tree : Tree) :
    Represented A (fun C x ↦ tree.realize (fieldDerivatives C x) z) := by
  induction tree with
  | direction => exact ⟨ClearedExpression.const A z⟩
  | k u v hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 0) A (fun i C x ↦ ([] : List (Space d)).get i)
    intro i
    exact Fin.elim0 i
  | j a u v ha hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 1) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i; assumption
  | hess a b u v ha hb hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 2) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption
  | third a b c u v ha hb hc hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 3) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z,c.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption
  | fourth a b c e u v ha hb hc he hu hv =>
    refine cubicProduct ?_ hu hv
    apply Represented.symmetricJet (n := 4) A (fun i C x ↦ ([a.realize (fieldDerivatives C x) z,b.realize (fieldDerivatives C x) z,c.realize (fieldDerivatives C x) z,e.realize (fieldDerivatives C x) z] : List (Space d)).get i)
    intro i
    fin_cases i <;> assumption

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem timePolynomial (A : LineChart (Space d) (Cubic d)) (z : (Space d)) (t : ℝ) (P : TimePolynomial) :
    Represented A (fun C x ↦ value P (Tree.realize (fieldDerivatives C x) z) t) := by
  induction P with
  | nil => exact ⟨ClearedExpression.const A 0⟩
  | cons m ms ih => exact ((realized A z m.tree).scale ((m.coeff:ℝ)*t^m.power)).add ih

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
theorem sixth (A : LineChart (Space d) (Cubic d)) (z : (Space d)) :
    Represented A (fun C x ↦ value affineSixth (Tree.realize (fieldDerivatives C x) z) 0+
      value higherSixth (Tree.realize (fieldDerivatives C x) z) 0) :=
  (timePolynomial A z 0 affineSixth).add (timePolynomial A z 0 higherSixth)

end Represented
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem smooth_inverse_germs {W : Set E} (hW : IsOpen W) {f : E → F} (hf : ContDiffOn ℝ ∞ f W)
    {p : E} (hp : p ∈ W) (hinv : (fderiv ℝ f p).IsInvertible) :
    ∃ (V : Set F) (r : F → E), IsOpen V ∧ f p ∈ V ∧ r (f p)=p ∧ ContDiffOn ℝ ∞ r V ∧
      ∀ q ∈ V, r q ∈ W ∧ f (r q)=q ∧ (r ∘ f) =ᶠ[𝓝 (r q)] id := by
  obtain ⟨L,hL⟩ := hinv
  have hc := hf.contDiffAt (hW.mem_nhds hp)
  have hd : HasFDerivAt f (L : E →L[ℝ] F) p := hL ▸ (hc.differentiableAt (by simp)).hasFDerivAt
  let P := hc.toOpenPartialHomeomorph f hd (by simp)
  have hP : p ∈ P.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hi : InjOn f P.source := P.injOn
  obtain ⟨V,r,hV,hpV,hrp,hr,hs⟩ := smooth_spatial_inverse (hW.inter P.open_source) (hf.mono inter_subset_left)
    ⟨hp,hP⟩ ⟨L,hL⟩
  refine ⟨V,r,hV,hpV,hrp,hr,?_⟩
  intro q hq
  obtain ⟨hw,he,_⟩ := hs q hq
  refine ⟨hw.1,he,?_⟩
  have hn : ∀ᶠ y in 𝓝 (r q), f y ∈ V := (hf.contDiffAt (hW.mem_nhds hw.1)).continuousAt (hV.mem_nhds (he.symm ▸ hq))
  filter_upwards [hn,P.open_source.mem_nhds hw.2] with y hv hy
  exact hi (hs _ hv).1.2 hy (hs _ hv).2.1

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Polynomial
open scoped ContDiff
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

def fiber (P : Polynomial (SmoothCoefficient W)) (x : E) : Polynomial ℝ := P.map (evaluateCoefficient x)

theorem smooth_fiber_eval (P : Polynomial (SmoothCoefficient W)) :
    ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ (fiber P q.1).eval q.2) (W ×ˢ univ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [fiber,Polynomial.map_add,Polynomial.eval_add] using hP.add hQ
  | monomial j a =>
    simp only [fiber,Polynomial.map_monomial,Polynomial.eval_monomial]
    have proj : MapsTo (Prod.fst : E × ℝ → E) (W ×ˢ univ) W := fun _ h ↦ h.1
    exact (a.property.comp contDiffOn_fst proj).mul (contDiffOn_snd.pow j)

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
variable {W : Set E}

structure ScalarChart (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  domain : Set E
  isOpen_domain : IsOpen domain
  val : E → ℝ
  smooth : ContDiffOn ℝ ∞ val domain

private theorem scalar_invertible {a : ℝ} (ha : a≠0) : (ContinuousLinearMap.toSpanSingleton ℝ a).IsInvertible := by
  let f := ContinuousLinearMap.toSpanSingleton ℝ a
  have hb : Function.Bijective f.toLinearMap := by
    constructor
    · intro x y h
      change x*a=y*a at h
      exact mul_right_cancel₀ ha h
    · intro y
      exact ⟨y/a,by change y/a*a=y; field_simp⟩
  refine ⟨(LinearEquiv.ofBijective f.toLinearMap hb).toContinuousLinearEquiv,?_⟩
  ext
  rfl

theorem countable_simple_root_charts (P : Polynomial (SmoothCoefficient W)) (hW : IsOpen W) :
    ∃ S : Set (ScalarChart E), S.Countable ∧ ∀ x ∈ W, ∀ z : ℝ,
      (fiber P x).eval z=0 → (fiber P x).derivative.eval z≠0 →
      ∃ s ∈ S, x ∈ s.domain ∧ s.val x=z := by
  let f := fun v : E × ℝ ↦ (fiber P v.1).eval v.2
  let df := fun v : E × ℝ ↦ (fiber P v.1).derivative.eval v.2
  let O := (W ×ˢ (univ : Set ℝ)) ∩ df ⁻¹' ({0}ᶜ : Set ℝ)
  have hdf : ContinuousOn df (W ×ˢ univ) := by
    simpa only [df,fiber,Polynomial.derivative_map] using (smooth_fiber_eval P.derivative).continuousOn
  have hO : IsOpen O := hdf.isOpen_inter_preimage (hW.prod isOpen_univ) isClosed_singleton.isOpen_compl
  have hf : ContDiffOn ℝ ∞ f O := (smooth_fiber_eval P).mono inter_subset_left
  have hinv (v : E × ℝ) (hv : v ∈ O) : (fderiv ℝ f v ∘L .inr ℝ E ℝ).IsInvertible := by
    have hl := ((hf.contDiffAt (hO.mem_nhds hv)).differentiableAt (by decide)).hasFDerivAt
    have hcomp := hl.comp v.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) v.1 v.2)
    have hd := ((fiber P v.1).hasDerivAt v.2).hasFDerivAt
    have he : (fderiv ℝ f v ∘L .inr ℝ E ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (df v) := hcomp.unique hd
    rw [he]
    exact scalar_invertible hv.2
  let T := {v : E × ℝ | v ∈ O ∧ f v=0}
  have charts (v : T) : ∃ (D : Set (E × ℝ)) (s : ScalarChart E), IsOpen D ∧ v.val ∈ D ∧
      ∀ y ∈ D, y.1 ∈ s.domain ∧ (f y=0 → s.val y.1=y.2) := by
    obtain ⟨V,D,s,hV,hD,hvD,hs,_,hgraph⟩ := smooth_implicit_patch hO hf hinv v.property.1
    refine ⟨D,⟨V,hV,s,hs⟩,hD,hvD,?_⟩
    intro y hy
    exact ⟨(hgraph y hy).1,fun h ↦ (hgraph y hy).2 (h.trans v.property.2.symm)⟩
  choose D s hD hbase hgraph using charts
  obtain ⟨I,hI,he⟩ := eq_open_union_countable D hD
  refine ⟨s '' I,hI.image s,?_⟩
  intro x hx z hz hd
  have hT : (x,z) ∈ T := ⟨⟨⟨hx,trivial⟩,hd⟩,hz⟩
  have hmem : (x,z) ∈ ⋃ i ∈ I, D i := he ▸ mem_iUnion.mpr ⟨⟨(x,z),hT⟩,hbase _⟩
  obtain ⟨i,hmem⟩ := mem_iUnion.mp hmem
  obtain ⟨hi,hy⟩ := mem_iUnion.mp hmem
  exact ⟨s i,mem_image_of_mem s hi,(hgraph i _ hy).1,(hgraph i _ hy).2 hz⟩

private theorem exists_simple_derived_root {P : Polynomial ℝ} (hP : P≠0) {z : ℝ} (hz : P.eval z=0) :
    ∃ j : ℕ, ((Polynomial.derivative^[j]) P).eval z=0 ∧
      ((Polynomial.derivative^[j]) P).derivative.eval z≠0 := by
  classical
  have hex : ∃ j : ℕ, ((Polynomial.derivative^[j]) P).eval z≠0 := by
    refine ⟨P.natDegree,?_⟩
    rw [← Polynomial.factorial_smul_hasseDeriv,LinearMap.smul_apply,Polynomial.hasseDeriv_natDegree_eq_C]
    simp [Polynomial.leadingCoeff_ne_zero.mpr hP,Nat.factorial_ne_zero]
  have hn := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro he
    rw [he,Function.iterate_zero_apply] at hn
    exact hn hz
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨j,?_,?_⟩
  · by_contra h
    exact Nat.find_min hex (by omega : j< Nat.find hex) h
  · simpa only [hj,Function.iterate_succ_apply'] using hn

theorem countable_root_charts (P : Polynomial (SmoothCoefficient W)) (hW : IsOpen W) :
    ∃ S : Set (ScalarChart E), S.Countable ∧ ∀ x ∈ W, fiber P x≠0 → ∀ z : ℝ,
      (fiber P x).eval z=0 → ∃ s ∈ S, x ∈ s.domain ∧ s.val x=z := by
  choose S hS hcover using fun j : ℕ ↦ countable_simple_root_charts ((Polynomial.derivative^[j]) P) hW
  refine ⟨⋃ j, S j,countable_iUnion hS,?_⟩
  intro x hx hP z hz
  obtain ⟨j,h₀,h₁⟩ := exists_simple_derived_root hP hz
  have he : fiber ((Polynomial.derivative^[j]) P) x=(Polynomial.derivative^[j]) (fiber P x) :=
    (Polynomial.iterate_derivative_map P (evaluateCoefficient x) j).symm
  obtain ⟨s,hs,hxD,hv⟩ := hcover j x hx z (he ▸ h₀) (he ▸ h₁)
  exact ⟨s,mem_iUnion.mpr ⟨j,hs⟩,hxD,hv⟩

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

def radialObjective (c : (Cubic d)) (z : (Space d)) : ℝ := directionProfile z c-‖z‖^4

theorem directionProfile_smul (c : (Cubic d)) (s : ℝ) (e : (Space d)) :
    directionProfile (s • e) c=s^3*directionProfile e c := by
  simp only [directionProfile_apply,K_smul_left,K_smul_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem directionProfile_le_radial (c : (Cubic d)) (v : (Space d)) :
    directionProfile v c ≤ amplitude c*‖v‖^3 := by
  have h := cubic_diagonal_norm_bound c (amplitude c) (amplitude_nonneg c) (by
    intro w hw
    rw [← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hw]) c) v
  rw [directionProfile_apply]
  calc
    _ ≤ ‖K c v v‖*‖v‖ := real_inner_le_norm _ _
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg v)]

theorem continuous_radialObjective (c : (Cubic d)) : Continuous (radialObjective c) :=
  (continuous_directionProfile.comp (Continuous.prodMk_right c)).sub (continuous_norm.pow _)

theorem normalized_radial_max {c : (Cubic d)} (ha : 0< amplitude c) {z : (Space d)}
    (hm : ∀ v, radialObjective c v ≤ radialObjective c z) :
    z≠0 ∧ ‖‖z‖⁻¹ • z‖=1 ∧ directionProfile (‖z‖⁻¹ • z) c=amplitude c := by
  obtain ⟨e,hu,he⟩ := exists_unit_max_of_pos ha
  have hs (r : ℝ) (hr : 0≤ r) :
      radialObjective c (r • e)=r^3*amplitude c-r^4 := by
    simp [radialObjective,directionProfile_smul,he,norm_smul,abs_of_nonneg hr,hu]
  have h₀ : z≠0 := by
    rintro rfl
    have h := hm ((amplitude c / 2) • e)
    rw [hs _ (by positivity)] at h
    have hz : radialObjective c 0=0 := by simp [radialObjective,directionProfile_apply,K]
    rw [hz] at h
    nlinarith only [h,pow_pos ha 4]
  have hn := norm_pos_iff.mpr h₀
  have hu' : ‖‖z‖⁻¹ • z‖=1 := by simp [norm_smul,hn.ne']
  refine ⟨h₀,hu',?_⟩
  have h := hm (‖z‖ • e)
  rw [hs _ hn.le] at h
  have he' : directionProfile z c=amplitude c*‖z‖^3 := by
    apply le_antisymm (directionProfile_le_radial c z)
    dsimp only [radialObjective] at h
    rw [mul_comm (amplitude c)]
    linarith only [h]
  rw [directionProfile_smul,he']
  field_simp

theorem radial_perturbation_limit (c : (Cubic d)) (L : (Space d) → ℝ) (hL : Continuous L)
    (hpos : ∀ z, 0≤ L z) (hzero : L 0=0) :
    ∃ (w : (Space d)) (t : ℕ → ℝ) (z : ℕ → (Space d)), Tendsto t atTop (𝓝 0) ∧ (∀ j, 0< t j) ∧
      Tendsto z atTop (𝓝 w) ∧ (∀ j v, radialObjective c v-t j*L v ≤ radialObjective c (z j)-t j*L (z j)) ∧
      ∀ v, radialObjective c v ≤ radialObjective c w := by
  let s : ℕ → ℝ := fun j ↦ 1/((j:ℝ)+1)
  have hs (j : ℕ) : 0< s j := by dsimp [s]; positivity
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let B := closedBall (0:(Space d)) (amplitude c+1)
  have hB : IsCompact B := isCompact_closedBall _ _
  have h₀ : (0:(Space d)) ∈ B := mem_closedBall_self (by linarith [amplitude_nonneg c])
  let P := fun j z ↦ radialObjective c z-s j*L z
  have hex (j : ℕ) : ∃ z ∈ B, ∀ v, P j v ≤ P j z := by
    have hc : Continuous (P j) := (continuous_radialObjective c).sub (continuous_const.mul hL)
    obtain ⟨z,hz,hm⟩ := hB.exists_isMaxOn ⟨0,h₀⟩ hc.continuousOn
    refine ⟨z,hz,fun v ↦ ?_⟩
    by_cases hv : v ∈ B
    · exact isMaxOn_iff.mp hm v hv
    · apply le_trans _ (isMaxOn_iff.mp hm 0 h₀)
      have hnorm : amplitude c+1<‖v‖ := by simpa [B,mem_closedBall,dist_zero_right] using hv
      have hdiff : 0≤‖v‖-amplitude c := by linarith
      have hpow : 0≤‖v‖^3 := by positivity
      have hpr := directionProfile_le_radial c v
      have hz₀ : P j 0=0 := by simp [P,radialObjective,directionProfile_apply,K,hzero]
      rw [hz₀]
      dsimp only [P,radialObjective]
      nlinarith only [mul_nonneg hdiff hpow,hpr,mul_nonneg (hs j).le (hpos v)]
  choose u hu hmax using hex
  obtain ⟨w,_,φ,hφ,hlim⟩ := hB.tendsto_subseq hu
  have ht := hst.comp hφ.tendsto_atTop
  refine ⟨w,s ∘ φ,u ∘ φ,ht,fun j ↦ hs _,hlim,fun j v ↦ hmax _ _,?_⟩
  intro v
  have hleft := (tendsto_const_nhds (x := radialObjective c v)).sub (ht.mul_const (L v))
  have hright := ((continuous_radialObjective c).continuousAt.tendsto.comp hlim).sub
    (ht.mul (hL.continuousAt.tendsto.comp hlim))
  simpa only [zero_mul,sub_zero] using le_of_tendsto_of_tendsto' hleft hright (fun j ↦ hmax (φ j) v)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity
variable {n : ℕ}

def coordinateStep (z : Fin n → ℝ) (i : Fin n) (t : ℝ) (j : Fin n) : ℝ :=
  z j+t*(if j=i then 1 else 0)

@[simp] theorem coordinateStep_zero (z : Fin n → ℝ) (i : Fin n) : coordinateStep z i 0=z := by
  funext j
  simp [coordinateStep]

theorem hasDerivAt_coordinateStep (z : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun t ↦ coordinateStep z i t j) (if j=i then 1 else 0) 0 := by
  simpa [coordinateStep] using (((hasDerivAt_id (0:ℝ)).mul_const (if j=i then (1:ℝ) else 0)).const_add (z j))

theorem hasDerivAt_eval_coordinate (f : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (coordinateStep z i t) f)
      (MvPolynomial.eval z (MvPolynomial.pderiv i f)) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0:ℝ) a
  | add f g hf hg =>
    simpa only [map_add] using hf.fun_add hg
  | mul_X f j hf =>
    have h := hf.fun_mul (hasDerivAt_coordinateStep z i j)
    by_cases hij : j=i
    · subst j
      simpa [MvPolynomial.pderiv_mul,mul_comm,add_comm] using h
    · simpa [MvPolynomial.pderiv_mul,hij,coordinateStep,mul_comm] using h

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

def radialPolynomial {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W) :
    MvPolynomial (Fin d) (SmoothCoefficient W) :=
  (∑ i, ∑ j, ∑ k, MvPolynomial.C (cubicCoordinate hC i j k) *
    MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) -
    (∑ i : Fin d, MvPolynomial.X i^2)^2

theorem eval_radialPolynomial {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (z : Fin d → ℝ) :
    MvPolynomial.eval z (specialize (radialPolynomial hC) p) =
      radialObjective (C p) (WithLp.toLp 2 z) := by
  rw [radialObjective,directionProfile_apply,expand_cubic,
    show ‖(WithLp.toLp 2 z : (Space d))‖^4=(‖(WithLp.toLp 2 z : (Space d))‖^2)^2 by ring,
    EuclideanSpace.real_norm_sq_eq]
  simp [radialPolynomial,specialize,cubicCoordinate,evaluateCoefficient]

def evenPenalty (b : ℕ) (z : Fin d → ℝ) : ℝ :=
  (∑ j, z j^(2*b+2))/(2*(b:ℝ)+2)

theorem evenPenalty_nonneg (b : ℕ) (z : Fin d → ℝ) : 0≤ evenPenalty b z := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro j _
  rw [show 2*b+2=2*(b+1) by omega,pow_mul]
  positivity

theorem hasDerivAt_evenPenalty (b : ℕ) (z : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s ↦ evenPenalty b (coordinateStep z i s)) (z i^(2*b+1)) 0 := by
  have h (j : Fin d) := (hasDerivAt_coordinateStep z i j).fun_pow (2*b+2)
  have hd := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ h j)).div_const (2*(b:ℝ)+2)
  change HasDerivAt (fun s ↦ (∑ j : Fin d, (coordinateStep z i s j)^(2*b+2)) /
    (2*(b:ℝ)+2)) (z i^(2*b+1)) 0
  have hden : 2*(b:ℝ)+2 ≠ 0 := by positivity
  apply hd.congr_deriv
  simp [coordinateStep_zero, mul_ite, show 2*b+2-1=2*b+1 by omega]
    <;> field_simp [hden] <;> ring

theorem critical_radial_perturbation {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (b : ℕ) (t : ℝ) {z : (Space d)} (hm : ∀ v : (Space d),
      radialObjective (C p) v-t*evenPenalty b v.ofLp ≤ radialObjective (C p) z-t*evenPenalty b z.ofLp)
    (i : Fin d) :
    t*z i^(2*b+1)=(MvPolynomial.pderiv i (radialPolynomial hC)).eval₂ (evaluateCoefficient p) z.ofLp := by
  let f := specialize (radialPolynomial hC) p
  let g := fun s ↦ MvPolynomial.eval (coordinateStep z.ofLp i s) f-t*evenPenalty b (coordinateStep z.ofLp i s)
  have hg : IsLocalMax g 0 := by
    apply Filter.Eventually.of_forall
    intro s
    change g s≤ g 0
    simpa only [g,f,eval_radialPolynomial,coordinateStep_zero,WithLp.toLp_ofLp] using
      hm (WithLp.toLp 2 (coordinateStep z.ofLp i s))
  have hd := (hasDerivAt_eval_coordinate f z.ofLp i).fun_sub ((hasDerivAt_evenPenalty b z.ofLp i).const_mul t)
  have he := hg.hasDerivAt_eq_zero hd
  rw [MvPolynomial.eval₂_eq_eval_map]
  change _=MvPolynomial.eval z.ofLp (specialize (MvPolynomial.pderiv i (radialPolynomial hC)) p)
  rw [specialize_pderiv]
  exact (sub_eq_zero.mp he).symm

theorem polynomial_perturbation_limit {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hC : ContDiffOn ℝ ∞ C W)
    (p : (Space d)) (b : ℕ) :
    ∃ (w : (Space d)) (t : ℕ → ℝ) (z : ℕ → (Space d)), Tendsto t atTop (𝓝 0) ∧ (∀ j, 0< t j) ∧
      Tendsto z atTop (𝓝 w) ∧ (∀ j i, t j*(z j i)^(2*b+1) =
        (MvPolynomial.pderiv i (radialPolynomial hC)).eval₂ (evaluateCoefficient p) (z j).ofLp) ∧
      ∀ v, radialObjective (C p) v≤ radialObjective (C p) w := by
  let L := fun z : (Space d) ↦ evenPenalty b z.ofLp
  have hL : Continuous L := by
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).pow _
  have h₀ : L 0=0 := by simp [L,evenPenalty]
  obtain ⟨w,t,z,ht,hpos,hz,hm,hmax⟩ := radial_perturbation_limit (C p) L hL (fun z ↦ evenPenalty_nonneg b _) h₀
  exact ⟨w,t,z,ht,hpos,hz,fun j i ↦ critical_radial_perturbation hC p b (t j) (hm j) i,hmax⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

def scaledCoordinates {R : Type*} [CommRing R] (H : Polynomial (Polynomial R)) :
    Polynomial (Polynomial R) :=
  H.eval₂ (Polynomial.mapRingHom (Polynomial.C : R →+* Polynomial R))
    (Polynomial.X * Polynomial.C Polynomial.X)

theorem eval_scaledCoordinates {R : Type*} [CommRing R] (H : Polynomial (Polynomial R))
    (φ : R →+* ℝ) (t z : ℝ) :
    (scaledCoordinates H).eval₂ (Polynomial.eval₂RingHom φ z) t =
      H.eval₂ (Polynomial.eval₂RingHom φ t) (t*z) := by
  have hc : (Polynomial.eval₂RingHom φ z).comp Polynomial.C = φ := by ext x; simp
  induction H using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [scaledCoordinates,Polynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | monomial k a =>
    simp [scaledCoordinates,Polynomial.eval₂_monomial,Polynomial.eval₂_map,hc,
      Polynomial.eval₂_pow,Polynomial.eval₂_mul,Polynomial.coe_eval₂RingHom] <;> left <;> ring

theorem scaledCoordinates_has_coefficient {R : Type*} [CommRing R] {H : Polynomial (Polynomial R)}
    (hm : H.Monic) (φ : R →+* ℝ) :
    ∃ j, ((scaledCoordinates H).coeff j).map φ≠0 := by
  classical
  by_contra h
  push Not at h
  let M := H.map (Polynomial.eval₂RingHom φ (1:ℝ))
  have hM : M=0 := by
    apply Polynomial.funext
    intro z
    have hc : (scaledCoordinates H).map (Polynomial.eval₂RingHom φ z)=0 := by
      ext j
      rw [Polynomial.coeff_map,Polynomial.coeff_zero]
      change ((scaledCoordinates H).coeff j).eval₂ φ z=0
      rw [Polynomial.eval₂_eq_eval_map,h,Polynomial.eval_zero]
    have he := eval_scaledCoordinates H φ 1 z
    rw [Polynomial.eval₂_eq_eval_map,hc,Polynomial.eval_zero,one_mul] at he
    simpa [M,Polynomial.eval_map] using he.symm
  exact (hm.map (Polynomial.eval₂RingHom φ (1:ℝ))).ne_zero hM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}

theorem limiting_coordinate_polynomial {H : Polynomial (Polynomial (SmoothCoefficient W))} (hm : H.Monic)
    {U : Set E} (hU : IsOpen U) (hn : U.Nonempty) (hUW : U ⊆ W) :
    ∃ (V : Set E) (q : Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      (∀ x ∈ V, fiber q x≠0) ∧ ∀ x ∈ V, ∀ (t z : ℕ → ℝ) (w : ℝ),
        Tendsto t atTop (𝓝 0) → Tendsto z atTop (𝓝 w) → (∀ j, t j≠0) →
        (∀ j, H.eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (t j)) (t j*z j)=0) →
        (fiber q x).eval w=0 := by
  classical
  let P := scaledCoordinates H
  have hex : ∃ j, ∃ x ∈ U, fiber (P.coeff j) x≠0 := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨j,hj⟩ := scaledCoordinates_has_coefficient hm (evaluateCoefficient (W := W) x)
    exact ⟨j,x,hx,hj⟩
  let r := Nat.find hex
  obtain ⟨p,hp,hr⟩ := Nat.find_spec hex
  change fiber (P.coeff r) p≠0 at hr
  have low {j : ℕ} (hj : j< r) {x : E} (hx : x ∈ U) : fiber (P.coeff j) x=0 := by
    by_contra hne
    exact Nat.find_min hex hj ⟨x,hx,hne⟩
  obtain ⟨b,hb⟩ : ∃ b, (fiber (P.coeff r) p).coeff b≠0 := by
    by_contra h
    push Not at h
    apply hr
    ext j
    exact (h j).trans (Polynomial.coeff_zero j).symm
  let F := ((P.coeff r).coeff b).val
  let V := U ∩ F ⁻¹' ({0}ᶜ : Set ℝ)
  have hV : IsOpen V := (((P.coeff r).coeff b).property.continuousOn.mono hUW).isOpen_inter_preimage
    hU isClosed_singleton.isOpen_compl
  have hcoeff (x : E) : (fiber (P.coeff r) x).coeff b=F x := Polynomial.coeff_map ..
  refine ⟨V,P.coeff r,hV,⟨p,hp,by change F p≠0; simpa only [hcoeff] using hb⟩,inter_subset_left,?_,?_⟩
  · intro x hx h
    have h₀ := congrArg (fun q : Polynomial ℝ ↦ q.coeff b) h
    exact hx.2 (by change F x=0; simpa only [hcoeff,Polynomial.coeff_zero] using h₀)
  intro x hx t z w ht hz ht₀ hroot
  let Q := fun j ↦ fiber (P.coeff j) x
  let G := fun u : ℝ × ℝ ↦ ∑ j ∈ P.support, if r≤ j then (Q j).eval u.2*u.1^(j-r) else 0
  have hG : Continuous G := by
    apply continuous_finsetSum
    intro j _
    by_cases h : r≤ j
    · simp only [if_pos h]
      exact ((Q j).continuous.comp continuous_snd).mul (continuous_fst.pow _)
    · simp only [if_neg h]
      exact continuous_const
  have atzero : G (0,w)=(Q r).eval w := by
    dsimp only [G]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj
      by_cases h : r≤ j
      · have hpos : j-r≠0 := by omega
        simp [h,hpos]
      · simp [h]
    · intro h
      have he : P.coeff r=0 := Polynomial.notMem_support_iff.mp h
      simp [Q,fiber,he]
  have hdiv (j : ℕ) : G (t j,z j)=0 := by
    have he := (eval_scaledCoordinates H (evaluateCoefficient x) (t j) (z j)).trans (hroot j)
    have hf : (t j)^r*G (t j,z j)=P.eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (z j)) (t j) := by
      rw [Polynomial.eval₂_eq_sum]
      change (t j)^r*(∑ k ∈ P.support, _) = ∑ k ∈ P.support, _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hk : Polynomial.eval₂RingHom (evaluateCoefficient x) (z j) (P.coeff k)=(Q k).eval (z j) := by
        exact Polynomial.eval₂_eq_eval_map _
      change (t j)^r*(if r≤ k then (Q k).eval (z j)*(t j)^(k-r) else 0) =
        Polynomial.eval₂RingHom (evaluateCoefficient x) (z j) (P.coeff k)*(t j)^k
      rw [hk]
      by_cases h : r≤ k
      · rw [if_pos h,show t j^k=t j^r*t j^(k-r) by rw [← pow_add,Nat.add_sub_of_le h]]
        ring
      · have hq : Q k=0 := low (lt_of_not_ge h) hx.1
        simp [h,hq]
    exact (mul_eq_zero.mp (hf.trans he)).resolve_left (pow_ne_zero _ (ht₀ j))
  have htend := hG.continuousAt.tendsto.comp (ht.prodMk_nhds hz)
  have hlim : Tendsto (fun j ↦ G (t j,z j)) atTop (𝓝 (G (0,w))) := htend
  have h₀ : Tendsto (fun j ↦ G (t j,z j)) atTop (𝓝 0) := by
    simpa only [hdiv] using (show Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds)
  rw [← atzero]
  exact tendsto_nhds_unique hlim h₀

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set MvPolynomial
namespace EuclideanMidpointRigidity

variable {R : Type} [CommRing R] {n : ℕ}

def powerReductionIdeal (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range fun i ↦ (MvPolynomial.X i)^m-g i)

theorem finite_power_reduction (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m) :
    Module.Finite R ((MvPolynomial (Fin n) R) ⧸ powerReductionIdeal m g) := by
  classical
  let I := powerReductionIdeal m g
  let Q := (MvPolynomial (Fin n) R) ⧸ I
  let f : (MvPolynomial (Fin n) R) →ₐ[R] Q := Ideal.Quotient.mkₐ R I
  let mon := fun a : Fin n →₀ ℕ ↦ MvPolynomial.monomial a (1:R)
  let exp := fun u : Fin n → Fin m ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (u i : ℕ))
  let V : Submodule R Q := Submodule.span R (Set.range fun u ↦ f (mon (exp u)))
  have power (i : Fin n) : f (MvPolynomial.X i)^m=f (g i) := by
    apply sub_eq_zero.mp
    rw [← map_pow,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  let deg := fun a : Fin n →₀ ℕ ↦ ∑ i, a i
  have addDeg (a b : Fin n →₀ ℕ) : deg (a+b)=deg a+deg b := by simp [deg,Finset.sum_add_distrib]
  have small (i : Fin n) {a : Fin n →₀ ℕ} (ha : a ∈ (g i).support) : deg a< m := by
    have h := MvPolynomial.le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact h.trans_lt (hg i)
  have inside (a : Fin n →₀ ℕ) : f (mon a) ∈ V := by
    induction a using (measure deg).wf.induction with
    | h a ih =>
      by_cases hbox : ∀ i, a i< m
      · apply Submodule.subset_span
        refine ⟨fun i ↦ ⟨a i,hbox i⟩,?_⟩
        exact congrArg (fun b ↦ f (mon b)) (Finsupp.ext fun _ ↦ rfl)
      push Not at hbox
      obtain ⟨i,hi⟩ := hbox
      let β := a-Finsupp.single i m
      have hle : Finsupp.single i m ≤ a := by
        intro j
        by_cases hji : i=j
        · subst j; simpa using hi
        · simp [hji]
      have heq : β+Finsupp.single i m=a := tsub_add_cancel_of_le hle
      have hdeg : deg β+m=deg a := by
        rw [← heq,addDeg]
        simp [deg]
      have split : mon a=mon β*(MvPolynomial.X i)^m := by
        rw [← heq]
        simp [mon,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul]
      rw [split,map_mul,map_pow,power,← map_mul]
      have hsum : mon β*g i=∑ b ∈ (g i).support, (g i).coeff b • mon (β+b) := by
        conv_lhs => rhs; rw [(g i).as_sum]
        simp only [Finset.mul_sum,mon,MvPolynomial.monomial_mul,one_mul,
          MvPolynomial.smul_monomial,smul_eq_mul,mul_one]
      rw [hsum,map_sum]
      apply Submodule.sum_mem
      intro b hb
      rw [map_smul]
      apply Submodule.smul_mem
      apply ih
      change deg (β+b)< deg a
      rw [addDeg,← hdeg]
      exact Nat.add_lt_add_left (small i hb) _
  have htop : V=⊤ := by
    apply top_unique
    intro x _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    change f p ∈ V
    have he := congrArg f p.as_sum
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro b _
    have h : MvPolynomial.monomial b (p.coeff b)=p.coeff b • mon b := by
      simp [mon,MvPolynomial.smul_monomial]
    rw [h,map_smul]
    exact V.smul_mem _ (inside b)
  apply Module.Finite.of_fg_top
  rw [← htop]
  exact Submodule.fg_span (Set.finite_range _)

theorem monic_relation_of_power_reductions (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m)
    (i : Fin n) : ∃ h : Polynomial R, h.Monic ∧ Polynomial.aeval (MvPolynomial.X i) h ∈ powerReductionIdeal m g := by
  let I := powerReductionIdeal m g
  let Q := (MvPolynomial (Fin n) R) ⧸ I
  let _ : Module.Finite R Q := finite_power_reduction m g hg
  obtain ⟨h,hm,hz⟩ := IsIntegral.of_finite (R := R) (algebraMap (MvPolynomial (Fin n) R) Q (MvPolynomial.X i))
  refine ⟨h,hm,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change algebraMap (MvPolynomial (Fin n) R) Q (Polynomial.aeval (MvPolynomial.X i) h)=0
  rwa [← Polynomial.aeval_algebraMap_apply]

theorem specialized_power_relation (m : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree< m)
    (i : Fin n) : ∃ h : Polynomial R, h.Monic ∧ ∀ (φ : R →+* ℝ) (z : Fin n → ℝ),
      (∀ j, z j^m=(g j).eval₂ φ z) → h.eval₂ φ (z i)=0 := by
  obtain ⟨h,hm,hI⟩ := monic_relation_of_power_reductions m g hg i
  refine ⟨h,hm,?_⟩
  intro φ z hz
  let F := MvPolynomial.eval₂Hom φ z
  have hk : powerReductionIdeal m g ≤ RingHom.ker F := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub,map_pow]
    apply sub_eq_zero.mpr
    simpa only [F,MvPolynomial.eval₂Hom_X',MvPolynomial.coe_eval₂Hom] using (hz j)
  have he := RingHom.mem_ker.mp (hk hI)
  rw [Polynomial.aeval_def,Polynomial.hom_eval₂] at he
  have hcomp : F.comp (algebraMap R (MvPolynomial (Fin n) R))=φ := by
    ext a
    exact MvPolynomial.eval₂Hom_C φ z a
  simpa only [hcomp,F,MvPolynomial.eval₂Hom_X'] using he

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity

variable {R : Type} [CommRing R] {n : ℕ}

def scaledRightSide (k : ℕ) (g : (MvPolynomial (Fin n) R)) : MvPolynomial (Fin n) (Polynomial R) :=
  ∑ a ∈ g.support, MvPolynomial.monomial a
    (Polynomial.C (g.coeff a)*Polynomial.X^(k-∑ i, a i))

theorem scaledRightSide_degree {k : ℕ} {g : (MvPolynomial (Fin n) R)} (hg : g.totalDegree ≤ k) :
    (scaledRightSide k g).totalDegree ≤ k := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans ((MvPolynomial.le_totalDegree ha).trans hg)

theorem eval_scaledRightSide {k : ℕ} {g : (MvPolynomial (Fin n) R)} (hg : g.totalDegree ≤ k) (φ : R →+* ℝ)
    (t : ℝ) (z : Fin n → ℝ) :
    (scaledRightSide k g).eval₂ (Polynomial.eval₂RingHom φ t) (fun i ↦ t*z i) =
      t^k*g.eval₂ φ z := by
  classical
  rw [MvPolynomial.eval₂_eq' φ z g,Finset.mul_sum]
  change MvPolynomial.eval₂Hom _ _ (∑ a ∈ g.support, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hdeg := (MvPolynomial.le_totalDegree ha).trans hg
  rw [Finsupp.sum_fintype _ _ (by simp)] at hdeg
  rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow]
  simp only [map_mul,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X,
    mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have ht : t^(k-∑ i, a i)*t^(∑ i, a i)=t^k := by rw [← pow_add,Nat.sub_add_cancel hdeg]
  linear_combination (φ (g.coeff a)*(∏ i, z i ^ a i))*ht

theorem regularized_coordinate_relation (k : ℕ) (g : Fin n → (MvPolynomial (Fin n) R)) (hg : ∀ i, (g i).totalDegree ≤ k)
    (i : Fin n) : ∃ h : Polynomial (Polynomial R), h.Monic ∧ ∀ (φ : R →+* ℝ) (t : ℝ) (z : Fin n → ℝ),
      (∀ j, t*z j^(k+1)=(g j).eval₂ φ z) → h.eval₂ (Polynomial.eval₂RingHom φ t) (t*z i)=0 := by
  obtain ⟨h,hm,he⟩ := specialized_power_relation (k+1) (fun j ↦ scaledRightSide k (g j))
    (fun j ↦ Nat.lt_succ_of_le (scaledRightSide_degree (hg j))) i
  refine ⟨h,hm,?_⟩
  intro φ t z hz
  apply he (Polynomial.eval₂RingHom φ t) (fun j ↦ t*z j)
  intro j
  rw [eval_scaledRightSide (hg j),← hz j,mul_pow,pow_succ t]
  ring

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology
namespace EuclideanMidpointRigidity.SmoothPolynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E} {n : ℕ}

theorem regularized_coordinate_patch (g : Fin n → MvPolynomial (Fin n) (SmoothCoefficient W)) (k : ℕ)
    (hg : ∀ i, (g i).totalDegree≤ k) (hW : IsOpen W) (hn : W.Nonempty) :
    ∃ (V : Set E) (q : Fin n → Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ x ∈ V, ∀ i, fiber (q i) x≠0) ∧
      ∀ x ∈ V, ∀ (t : ℕ → ℝ) (z : ℕ → Fin n → ℝ) (w : Fin n → ℝ),
        Tendsto t atTop (𝓝 0) → (∀ j, t j≠0) → (∀ i, Tendsto (fun j ↦ z j i) atTop (𝓝 (w i))) →
        (∀ j i, t j*(z j i)^(k+1)=(g i).eval₂ (evaluateCoefficient x) (z j)) →
        ∀ i, (fiber (q i) x).eval (w i)=0 := by
  classical
  choose H hmon hrel using regularized_coordinate_relation k g hg
  let Q := fun (i : Fin n) (q : Polynomial (SmoothCoefficient W)) (x : E) ↦ fiber q x≠0 ∧
    ∀ (t z : ℕ → ℝ) (w : ℝ), Tendsto t atTop (𝓝 0) → Tendsto z atTop (𝓝 w) →
      (∀ j, t j≠0) →
      (∀ j, (H i).eval₂ (Polynomial.eval₂RingHom (evaluateCoefficient x) (t j)) (t j*z j)=0) →
      (fiber q x).eval w=0
  have aux (S : Finset (Fin n)) : ∃ (V : Set E) (q : Fin n → Polynomial (SmoothCoefficient W)),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧ ∀ i ∈ S, ∀ x ∈ V, Q i (q i) x := by
    induction S using Finset.induction_on with
    | empty => exact ⟨W,0,hW,hn,Subset.rfl,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨U,q,hU,hnU,hUW,hq⟩ := ih
      obtain ⟨V,q',hV,hnV,hVU,hne,hl⟩ := limiting_coordinate_polynomial (hmon i) hU hnU hUW
      refine ⟨V,Function.update q i q',hV,hnV,hVU.trans hUW,?_⟩
      intro a ha x hx
      rcases Finset.mem_insert.mp ha with rfl | h
      · rw [Function.update_self]
        exact ⟨hne _ hx,hl _ hx⟩
      · have hai : a≠i := by rintro rfl; exact hi h
        rw [Function.update_of_ne hai]
        exact hq a h x (hVU hx)
  obtain ⟨V,q,hV,hnV,hVW,hq⟩ := aux Finset.univ
  refine ⟨V,q,hV,hnV,hVW,fun x hx i ↦ (hq i (Finset.mem_univ i) x hx).1,?_⟩
  intro x hx t z w ht ht₀ hz he i
  apply (hq i (Finset.mem_univ i) x hx).2 t (fun j ↦ z j i) (w i) ht (hz i) ht₀
  exact fun j ↦ hrel i (evaluateCoefficient x) (t j) (z j) (he j)

end EuclideanMidpointRigidity.SmoothPolynomial

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

theorem maximizing_coordinate_patch {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W)
    (hn : W.Nonempty) (hC : ContDiffOn ℝ ∞ C W) :
    ∃ (V : Set (Space d)) (q : Fin d → Polynomial (SmoothCoefficient W)), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      (∀ x ∈ V, ∀ i, fiber (q i) x≠0) ∧ ∀ x ∈ V, ∃ w : (Space d),
        (∀ i, (fiber (q i) x).eval (w i)=0) ∧ ∀ v, radialObjective (C x) v≤ radialObjective (C x) w := by
  let g := fun i ↦ MvPolynomial.pderiv i (radialPolynomial hC)
  let b := Finset.univ.sup (fun i ↦ (g i).totalDegree)
  have hb (i : Fin d) : (g i).totalDegree≤ b := Finset.le_sup (f := fun i ↦ (g i).totalDegree) (Finset.mem_univ i)
  obtain ⟨V,q,hV,hnV,hVW,hq,hlim⟩ := regularized_coordinate_patch g (2*b)
    (fun i ↦ by have := hb i; omega) hW hn
  refine ⟨V,q,hV,hnV,hVW,hq,?_⟩
  intro x hx
  obtain ⟨w,t,z,ht,hpos,hz,he,hm⟩ := polynomial_perturbation_limit hC x b
  refine ⟨w,hlim x hx t (fun j ↦ (z j).ofLp) w.ofLp ht (fun j ↦ (hpos j).ne') ?_ he,hm⟩
  exact fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.tendsto.comp hz

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open SmoothPolynomial

variable {d : ℕ}

set_option maxHeartbeats 1200000 in
theorem continuous_joint_radialObjective :
    Continuous (fun p : (Cubic d) × (Space d) ↦ radialObjective p.1 p.2) :=
  continuous_directionProfile.sub (continuous_snd.norm.pow _)

set_option maxHeartbeats 1200000 in
private theorem closed_maximizing_graph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X × Y → ℝ) (z : X → Y) (hf : Continuous f) (hz : Continuous z) :
    IsClosed {x : X | ∀ v, f (x,v)≤ f (x,z x)} := by
  have hright : Continuous (fun x ↦ f (x,z x)) := hf.comp (continuous_id.prodMk hz)
  rw [show {x : X | ∀ v, f (x,v)≤ f (x,z x)}=⋂ v, {x : X | f (x,v)≤ f (x,z x)} by
    ext x; simp only [mem_ofPred_eq,mem_iInter]]
  apply isClosed_iInter
  intro v
  exact isClosed_le (hf.comp (continuous_id.prodMk (continuous_const (y := v)))) hright

set_option maxHeartbeats 1200000 in
private theorem closed_radial_graph {X : Type} [TopologicalSpace X] (c : X → (Cubic d)) (z : X → (Space d))
    (hc : Continuous c) (hz : Continuous z) :
    IsClosed {x : X | ∀ v, radialObjective (c x) v ≤ radialObjective (c x) (z x)} := by
  let f := fun p : X × (Space d) ↦ radialObjective (c p.1) p.2
  have hleft : Continuous (fun p : X × (Space d) ↦ c p.1) := hc.comp continuous_fst
  have hpair : Continuous (fun p : X × (Space d) ↦ (c p.1,p.2)) := hleft.prodMk continuous_snd
  have hf : Continuous f := Continuous.comp (g := fun p : (Cubic d) × (Space d) ↦ radialObjective p.1 p.2)
    (f := fun p : X × (Space d) ↦ (c p.1,p.2)) continuous_joint_radialObjective hpair
  exact closed_maximizing_graph f z hf hz

set_option maxHeartbeats 1200000 in
theorem smooth_maximizing_direction_on_subpatch {W : Set (Space d)} {C : (Space d) → (Cubic d)} (hW : IsOpen W)
    (hn : W.Nonempty) (hC : ContDiffOn ℝ ∞ C W) (ha : ∀ x ∈ W, 0< amplitude (C x)) :
    ∃ (U : Set (Space d)) (e : (Space d) → (Space d)), IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ ContDiffOn ℝ ∞ e U ∧
      ∀ x ∈ U, ‖e x‖=1 ∧ directionProfile (e x) (C x)=amplitude (C x) := by
  classical
  obtain ⟨V,q,hV,hnV,hVW,hq,hw⟩ := maximizing_coordinate_patch hW hn hC
  choose S hS hcharts using fun i ↦ countable_root_charts (q i) hW
  let (i : Fin d) : Countable (S i) := (hS i).to_subtype
  let I := (i : Fin d) → S i
  let D := fun l : I ↦ V ∩ ⋂ i, (l i).val.domain
  let z := fun (l : I) (x : (Space d)) ↦ (WithLp.toLp 2 (fun i ↦ (l i).val.val x) : (Space d))
  have hD (l : I) : IsOpen (D l) := hV.inter (isOpen_iInter_of_finite (fun i ↦ (l i).val.isOpen_domain))
  have hDW (l : I) : D l ⊆ W := inter_subset_left.trans hVW
  have hz (l : I) : ContDiffOn ℝ ∞ (z l) (D l) := by
    have h : ContDiffOn ℝ ∞ (fun x i ↦ (l i).val.val x) (D l) :=
      contDiffOn_pi.mpr fun i ↦ (l i).val.smooth.mono (fun x hx ↦ mem_iInter.mp hx.2 i)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp_contDiffOn h
  let F := fun l : I ↦ {x : D l | ∀ v, radialObjective (C x) v ≤ radialObjective (C x) (z l x)}
  let T := fun l : I ↦ ((↑) : D l → (Space d)) '' F l
  have hT (l : I) : IsLocallyClosed (T l) := by
    have hC' := (hC.continuousOn.mono (hDW l)).domRestrict
    have hz' := (hz l).continuousOn.domRestrict
    have hF : IsClosed (F l) := closed_radial_graph (X := D l) (fun u ↦ C u.val)
      (fun u ↦ z l u.val) hC' hz'
    apply hF.isLocallyClosed.image Topology.IsInducing.subtypeVal
    rw [Subtype.range_coe]
    exact (hD l).isLocallyClosed
  have cover : V ⊆ ⋃ l, T l := by
    intro x hx
    obtain ⟨w,hroot,hm⟩ := hw x hx
    have hc (i : Fin d) : ∃ s : S i, x ∈ s.val.domain ∧ s.val.val x=w i := by
      obtain ⟨s,hs,hxD,he⟩ := hcharts i x (hVW hx) (hq x hx i) (w i) (hroot i)
      exact ⟨⟨s,hs⟩,hxD,he⟩
    choose l hxl hl using hc
    have hxD : x ∈ D l := ⟨hx,mem_iInter.mpr hxl⟩
    have he : z l x=w := by ext i; exact hl i
    exact mem_iUnion.mpr ⟨l,⟨x,hxD⟩,by change ∀ v, _; rw [he]; exact hm,rfl⟩
  obtain ⟨l,U,hU,hnU,hUV,hUT⟩ := exists_subpatch_of_locallyClosed_cover hV hnV T hT cover
  have hUD : U ⊆ D l := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := hUT hx
    exact u.property
  have hnorm (x : (Space d)) (hx : x ∈ U) : z l x≠0 ∧ ‖‖z l x‖⁻¹ • z l x‖=1 ∧
      directionProfile (‖z l x‖⁻¹ • z l x) (C x)=amplitude (C x) := by
    obtain ⟨u,hu,he⟩ := hUT hx
    apply normalized_radial_max (ha x (hVW (hUV hx)))
    change ∀ v, radialObjective (C u.val) v ≤ radialObjective (C u.val) (z l u.val) at hu
    simpa only [← he] using hu
  have hzu := (hz l).mono hUD
  have hnn := hzu.norm ℝ (fun x hx ↦ (hnorm x hx).1)
  exact ⟨U,fun x ↦ ‖z l x‖⁻¹ • z l x,hU,hnU,hUV.trans hVW,
    (hnn.inv (fun x hx ↦ norm_ne_zero_iff.mpr (hnorm x hx).1)).smul hzu,fun x hx ↦ (hnorm x hx).2⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem MidpointJetEquations.amplitude_constant [ScalarJetAmplitude] {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hQ : MidpointJetEquations Ω C) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hC : ContDiffOn ℝ ∞ C Ω) :
    ∃ a : ℝ, ∀ p ∈ Ω, amplitude (C p)=a := by
  exact ScalarJetAmplitude.constant d Ω C hΩ hconn hC hQ

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ}

theorem RulingStrip.regular_amplitude [ScalarJetAmplitude] {S : LiftedSection d} {U : Set (Space d)} {r : ℝ} (R : RulingStrip S U r)
    {p : (Space d)} (hp : p ∈ U) {t : ℝ} (hd : S.lineChart.determinant p t≠0) :
    (fun y ↦ amplitude (S.continuedField y t)) =ᶠ[𝓝 p] (fun _ ↦ amplitude (S.continuedField p t)) := by
  let A := S.lineChart
  let Φ := A.position t
  let W := U ∩ (fun y ↦ A.determinant y t) ⁻¹' ({0} : Set ℝ)ᶜ
  have hW : IsOpen W := ((A.detFamily.smooth_space t).continuousOn.mono R.inside).isOpen_inter_preimage R.isOpen isClosed_singleton.isOpen_compl
  have hpW : p ∈ W := ⟨hp,hd⟩
  have hΦ : ContDiffOn ℝ ∞ Φ W := (S.smooth_position t).mono (inter_subset_left.trans R.inside)
  have hInv : (fderiv ℝ Φ p).IsInvertible := by
    rw [(A.hasJacobian p (R.inside hp) t).fderiv]
    exact JacobianPencil.regular hd
  obtain ⟨V,ψ,hV,hpV,hψp,hψ,hinv⟩ := smooth_inverse_germs hW hΦ hpW hInv
  let G := fun x ↦ S.continuedField (ψ x) t
  have hG : ContDiffOn ℝ ∞ G V := (S.continuedFamily.smooth_space t).comp hψ (fun x hx ↦ R.inside (hinv x hx).1.1)
  have hgerm (x : (Space d)) (hx : x ∈ V) : (fun y ↦ S.continuedField y t) =ᶠ[𝓝 (ψ x)] G ∘ Φ := by
    filter_upwards [(hinv x hx).2.2] with y hy
    change ψ (Φ y)=y at hy
    change S.continuedField y t=S.continuedField (ψ (Φ y)) t
    rw [hy]
  have hPhysical {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ((Space d) → Cubic d) → (Space d) → Z}
      (F : Represented A f) (hz : ∀ q ∈ S.domain, f S.field q=0) : ∀ x ∈ V, f G x=0 := by
    intro x hx
    obtain ⟨hw,he,_⟩ := hinv x hx
    have hmem : Φ (ψ x) ∈ V := he.symm ▸ hx
    have H := R.extend_expression F hz hV hG hw.1 hmem hw.2 (hgerm x hx)
    change f G (Φ (ψ x))=0 at H
    rwa [he] at H
  have hEq : MidpointJetEquations V G := ⟨fun p hp z ↦ hPhysical (Represented.quartic A z) (fun q hq ↦ S.equations.quartic hq z) p hp,
    fun p hp z ↦ hPhysical (Represented.sixth A z) (fun q hq ↦ S.equations.sixth hq z) p hp⟩
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hpV)
  obtain ⟨c,hc⟩ := (hEq.mono hB).amplitude_constant isOpen_ball (convex_ball _ _).isPreconnected (hG.mono hB)
  have hg := hgerm (Φ p) hpV
  rw [hψp] at hg
  have hnear : ∀ᶠ y in 𝓝 p, Φ y ∈ ball (Φ p) δ := (A.hasJacobian p (R.inside hp) t).continuousAt (ball_mem_nhds _ hδ)
  have he := hg.eq_of_nhds
  filter_upwards [hg,hnear] with y hy hb
  rw [hy,he]
  exact (hc _ hb).trans (hc _ (mem_ball_self hδ)).symm

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set
namespace EuclideanMidpointRigidity.Endpoint

private theorem translate_supremum {f : ℝ → ℝ} {a b h : ℝ} (ha : 0< a) (hb : BddAbove (range f))
    (he : ∀ x, f (x+h)=a*f x+b) : a*sSup (range f)+b=sSup (range f) := by
  let M := sSup (range f)
  have hM (x : ℝ) : f x≤ M := le_csSup hb (mem_range_self x)
  change a*M+b=M
  apply le_antisymm
  · have hupper : M≤(M-b)/a := csSup_le (range_nonempty f) (by
      rintro _ ⟨x,rfl⟩
      apply (le_div_iff₀ ha).mpr
      linarith only [he x,hM (x+h)])
    linarith only [(le_div_iff₀ ha).mp hupper]
  · apply csSup_le (range_nonempty f)
    rintro _ ⟨x,rfl⟩
    have hz := he (x-h)
    rw [sub_add_cancel] at hz
    linarith only [hz,mul_le_mul_of_nonneg_left (hM (x-h)) ha.le]

theorem bounded_affine_translates {f : ℝ → ℝ} {K : ℝ} (hb : ∀ x, |f x|≤ K)
    (he : ∀ h, ∃ a b : ℝ, 0< a ∧ ∀ x, f (x+h)=a*f x+b) : ∀ x y, f x=f y := by
  let M := sSup (range f)
  let N := sSup (range (fun x ↦ -f x))
  have hup : BddAbove (range f) := ⟨K,by rintro _ ⟨x,rfl⟩; exact (le_abs_self _).trans (hb x)⟩
  have hlo : BddAbove (range (fun x ↦ -f x)) := ⟨K,by rintro _ ⟨x,rfl⟩; exact (neg_le_abs _).trans (hb x)⟩
  have bound (x : ℝ) : f x≤ M ∧ -f x≤ N := ⟨le_csSup hup (mem_range_self x),le_csSup hlo (mem_range_self x)⟩
  intro x y
  obtain ⟨a,b,ha,hab⟩ := he (y-x)
  have hM : a*M+b=M := translate_supremum ha hup hab
  have hN : a*N+(-b)=N := translate_supremum ha hlo (fun z ↦ by change -f (z+(y-x))=a*(-f z)+(-b); rw [hab]; ring)
  have hh : (a-1)*(M+N)=0 := by linarith only [hM,hN]
  rcases mul_eq_zero.mp hh with hr|hr
  · have ha1 : a=1 := by linarith
    rw [ha1,one_mul] at hM
    have hz := hab x
    rw [show x+(y-x)=y by ring,ha1,one_mul] at hz
    linarith
  · linarith only [hr,(bound x).1,(bound x).2,(bound y).1,(bound y).2]

theorem homogeneous_scalar_translation {g : ℝ → ℝ} {a : ℝ} (dg : ∀ x, HasDerivAt g (a*g x) x) (x h : ℝ) :
    g (x+h)=Real.exp (a*h)*g x := by
  let F := fun z ↦ Real.exp (-(a*z))*g z
  have hd (z : ℝ) : HasDerivAt F 0 z := by
    have ds := (Real.hasDerivAt_exp (-(a*z))).comp z ((hasDerivAt_id z).const_mul a).fun_neg
    convert ds.fun_mul (dg z) using 1 <;> first | rfl | dsimp; ring
  have eq := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt) (fun z _ ↦ (hd z).deriv)
    (mem_univ (x+h)) (mem_univ x)
  change Real.exp (-(a*(x+h)))*g (x+h)=Real.exp (-(a*x))*g x at eq
  rw [mul_add,neg_add,Real.exp_add,Real.exp_neg,Real.exp_neg] at eq
  field_simp [(Real.exp_pos (a*x)).ne',(Real.exp_pos (a*h)).ne'] at eq
  linarith only [eq]

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint
open LineSpace
private abbrev B := lineSpace (univ : Set ℝ) ℝ

private def shift (h : ℝ) (F : B) : B :=
  ⟨fun x ↦ F.val (x+h),F.property.1.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ _ ↦ mem_univ _),by simp⟩

private theorem operator_shift (A : ℝ[X]) (F : B) (h x : ℝ) :
    ((operator isOpen_univ A) (shift h F)).val x=((operator isOpen_univ A) F).val (x+h) := by
  rw [operator_sum _ _ A (Nat.lt_succ_self _) (mem_univ x),operator_sum _ _ A (Nat.lt_succ_self _) (mem_univ (x+h))]
  apply Finset.sum_congr rfl
  intro i _
  change _ • iteratedDeriv i (fun z ↦ F.val (z+h)) x=_
  rw [iteratedDeriv_comp_add_const]

private theorem bounded_root_product (m : Multiset ℝ) {F : B} {K : ℝ} (hb : ∀ x, |F.val x|≤ K)
    (ha : (operator isOpen_univ (m.map (fun r ↦ X-C r)).prod) F=0) : ∀ x y, F.val x=F.val y := by
  induction m using Multiset.induction_on generalizing F K with
  | empty =>
    have hF : F=0 := by simpa using ha
    simp [hF]
  | cons r m ih =>
    let A := (m.map (fun r ↦ X-C r)).prod
    let G := (operator isOpen_univ A) F
    have hg : ((operator isOpen_univ (X-C r)) G)=0 := by
      simpa only [Multiset.map_cons,Multiset.prod_cons,map_mul,Module.End.mul_apply,A,G] using ha
    have hdG (x : ℝ) : HasDerivAt G.val (r*G.val x) x := by
      have e := congrArg (fun H : B ↦ H.val x) hg
      rw [map_sub,show operator isOpen_univ X=LineSpace.derivative (V := ℝ) isOpen_univ from aeval_X _,
        show operator isOpen_univ (C r)=algebraMap ℝ (Module.End ℝ B) r from aeval_C _ _] at e
      change ((LineSpace.derivative isOpen_univ) G).val x-r*G.val x=0 at e
      rw [derivative_apply _ _ (mem_univ x)] at e
      rw [← sub_eq_zero.mp e]
      exact ((G.property.1.contDiffAt (univ_mem (f := 𝓝 x))).differentiableAt (by simp)).hasDerivAt
    apply bounded_affine_translates hb
    intro h
    let a := Real.exp (r*h)
    let T : B := shift h F-a • F
    have hT (x : ℝ) : |T.val x|≤ K+a*K := by
      change |F.val (x+h)-a*F.val x|≤_
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact add_le_add (hb _) (mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le)
    have hzero : operator isOpen_univ A T=0 := by
      apply ext_on
      intro x _
      simp only [T,map_sub,map_smul,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
        operator_shift,smul_eq_mul]
      change G.val (x+h)-a*G.val x=0
      exact sub_eq_zero.mpr (homogeneous_scalar_translation hdG x h)
    have H := ih hT hzero
    refine ⟨a,T.val 0,Real.exp_pos _,fun x ↦ ?_⟩
    have he := H x 0
    change F.val (x+h)-a*F.val x=T.val 0 at he
    linarith

theorem SolvesOn.bounded_entire_constant {A : ℝ[X]} {f : ℝ → ℝ} (H : SolvesOn isOpen_univ A f)
    (hm : A.Monic) (hs : A.Splits) {K : ℝ} (hb : ∀ x, |f x|≤ K) : ∀ x y, f x=f y := by
  let F := restrict f H.smooth
  have hF (x : ℝ) : F.val x=f x := LineSpace.restrict_apply _ (mem_univ x)
  have ha : (operator isOpen_univ (A.roots.map (fun r ↦ X-C r)).prod) F=0 := by
    rw [← hs.eq_prod_roots_of_monic hm]; exact H.equation
  intro x y
  exact (hF x).symm.trans ((bounded_root_product _ (fun t ↦ (hF t).symm ▸ hb t) ha x y).trans (hF y))

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Endpoint
namespace Endpoint
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem SolvesOn.apply_linear {W : Set ℝ} {hW : IsOpen W} {A : ℝ[X]} {f : ℝ → V}
    (H : SolvesOn hW A f) (L : V →L[ℝ] Z) : SolvesOn hW A (L ∘ f) := by
  apply (solvesOn_iff_sum (L.contDiff.comp_contDiffOn H.smooth) (Nat.lt_succ_self _)).mpr
  intro x hx
  have he (i : ℕ) : iteratedDeriv i (L ∘ f) x=L (iteratedDeriv i f x) := by
    rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_left (H.smooth.contDiffAt (hW.mem_nhds hx)) (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl i)]
    rfl
  simpa only [he,map_sum,map_smul,map_zero] using congrArg L ((solvesOn_iff_sum H.smooth (Nat.lt_succ_self _)).mp H x hx)

theorem SolvesOn.analytic_extension {W : Set ℝ} {hW : IsOpen W} {A : ℝ[X]} {f g : ℝ → V}
    (H : SolvesOn hW A f) {x : ℝ} (hx : x ∈ W) (hg : ContDiff ℝ ω g) (he : g =ᶠ[𝓝 x] f) :
    SolvesOn isOpen_univ A g := by
  let R := fun t ↦ ∑ i ∈ Finset.range (A.natDegree+1), A.coeff i • iteratedDeriv i g t
  have ha (i : ℕ) : ContDiff ℝ ω (iteratedDeriv i g) := by
    induction i with
    | zero => simpa using hg
    | succ i ih =>
      rw [iteratedDeriv_succ]
      apply ContDiff.deriv'
      simpa using ih
  have hr : ContDiff ℝ ω R := ContDiff.sum fun i _ ↦ contDiff_const.smul (ha i)
  have hzero : R =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [hW.mem_nhds hx,eventually_eventually_nhds.mpr he] with t ht heq
    have eq : g =ᶠ[𝓝 t] f := heq
    change ∑ i ∈ _, _ • iteratedDeriv i g t=0
    simpa only [fun i ↦ eq.iteratedDeriv_eq i] using (solvesOn_iff_sum H.smooth (Nat.lt_succ_self _)).mp H t ht
  have hz := hr.analyticOnNhd.eq_of_eventuallyEq (contDiff_const (c := (0:V)) (n := ω)).analyticOnNhd hzero
  apply (solvesOn_iff_sum ((hg.of_le (show (∞:WithTop ℕ∞)≤ω by simp)).contDiffOn) (Nat.lt_succ_self _)).mpr
  exact fun t _ ↦ congrFun hz t

end Endpoint

theorem LiftedSection.continued_equation [ScalarJetAmplitude] {d : ℕ} (S : LiftedSection d) {p : Space d} (hp : p ∈ S.domain)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q)) :
    SolvesOn isOpen_univ (S.rulingPolynomial p) (S.continuedField p) := by
  obtain ⟨_,_,_,h₀,H⟩ := S.tensor_ruling_ode hp hm hc
  exact H.analytic_extension h₀ (S.continuedFamily.analytic_time hp) (S.continuedField_germ hp hm hc)

theorem LiftedSection.bounded_observation_constant [ScalarJetAmplitude] {d : ℕ} (S : LiftedSection d) {p : Space d} (hp : p ∈ S.domain)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q))
    (L : Cubic d →L[ℝ] ℝ) {K : ℝ} (hK : ∀ t, |L (S.continuedField p t)|≤ K) :
    ∀ s t, L (S.continuedField p s)=L (S.continuedField p t) :=
  ((S.continued_equation hp hm hc).apply_linear L).bounded_entire_constant
    (S.rulingPolynomial_monic p) (S.tensor_ruling_ode hp hm hc).1 hK

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
open Endpoint

theorem bounded_of_locally_constant_off_roots {f : ℝ → ℝ} (hf : Continuous f) {P : ℝ[X]} (hP : P≠0)
    (h : ∀ x, ¬P.IsRoot x → f =ᶠ[𝓝 x] (fun _ ↦ f x)) : ∃ K, ∀ t, f t≤ K := by
  have hc {W : Set ℝ} (hW : IsOpen W) (hw : IsPreconnected W) (hr : ∀ x ∈ W, ¬P.IsRoot x) :
      ∃ a, ∀ x ∈ W, f x=a := by
    have hd (x : ℝ) (hx : x ∈ W) : HasDerivAt f 0 x :=
      (hasDerivAt_const x (f x)).congr_of_eventuallyEq (h x (hr x hx))
    exact hW.exists_is_const_of_deriv_eq_zero hw (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
      (fun {x} hx ↦ (hd x hx).deriv)
  obtain ⟨a,ha⟩ := eventually_atBot.mp (eventually_atBot_not_isRoot P hP)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_atTop_not_isRoot P hP)
  obtain ⟨u,hu⟩ := hc (W := Iio a) isOpen_Iio isPreconnected_Iio (fun x hx ↦ ha x hx.le)
  obtain ⟨v,hv⟩ := hc (W := Ioi b) isOpen_Ioi isPreconnected_Ioi (fun x hx ↦ hb x hx.le)
  obtain ⟨w,hw⟩ := ((isCompact_Icc (a := a) (b := b)).image hf).bddAbove
  refine ⟨max (max u v) w,fun t ↦ ?_⟩
  by_cases h₁ : t< a
  · rw [hu t h₁]; exact (le_max_left _ _).trans (le_max_left _ _)
  by_cases h₂ : b< t
  · rw [hv t h₂]; exact (le_max_right _ _).trans (le_max_left _ _)
  exact (hw (mem_image_of_mem f ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩)).trans (le_max_right _ _)

theorem LiftedSection.continued_constant_of_regular_maximum [ScalarJetAmplitude] {d : ℕ} (S : LiftedSection d) {p : Space d} (hp : p ∈ S.domain)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q))
    {P : ℝ[X]} (hP : P≠0) (h : ∀ x, ¬P.IsRoot x → (fun t ↦ amplitude (S.continuedField p t)) =ᶠ[𝓝 x] (fun _ ↦ amplitude (S.continuedField p x))) :
    ∀ s t, S.continuedField p s=S.continuedField p t := by
  obtain ⟨K,hK⟩ := bounded_of_locally_constant_off_roots (continuous_amplitude.comp (S.continuedFamily.analytic_time hp).continuous) hP h
  have hbound (z : Space d) (hz : z ∈ closedBall 0 1) (t : ℝ) : |directionProfile z (S.continuedField p t)|≤ K := by
    have hn : -z ∈ closedBall 0 1 := by simpa only [mem_closedBall,dist_zero_right,norm_neg] using hz
    have hl := (directionProfile_le_amplitude hn (S.continuedField p t)).trans (hK t)
    have hr := (directionProfile_le_amplitude hz (S.continuedField p t)).trans (hK t)
    have he (c : Cubic d) : directionProfile (-z) c= -directionProfile z c := by simp [directionProfile_apply,EuclideanMidpointRigidity.K]
    rw [he] at hl
    exact abs_le.mpr ⟨by linarith,hr⟩
  intro s t
  apply sub_eq_zero.mp
  apply (amplitude_eq_zero_iff _).mp
  obtain ⟨z,hz,he,_⟩ := exists_maximizing_direction (S.continuedField p s-S.continuedField p t)
  rw [he,map_sub,S.bounded_observation_constant hp hm hc (directionProfile z) (hbound z hz) s t,sub_self]

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric Polynomial
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ}

theorem RulingStrip.constant_line [ScalarJetAmplitude] {S : LiftedSection d} {U : Set (Space d)} {r : ℝ} (R : RulingStrip S U r)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q))
    {p : (Space d)} (hp : p ∈ U) : ∀ s t, S.continuedField p s=S.continuedField p t := by
  obtain ⟨P,hP,hdet⟩ := JacobianPencil.determinant_polynomial S.axialDirection p
  have hn : P≠0 := by intro h; simp [h] at hP
  apply S.continued_constant_of_regular_maximum (R.inside hp) hm hc hn
  intro x hx
  have hd : S.lineChart.determinant p x≠0 := by
    change JacobianPencil.determinant S.axialDirection p x≠0
    rw [← hdet x]
    exact hx
  let u := S.axialDirection p
  have hd₀ : Tendsto (fun h : ℝ ↦ p+h • u) (𝓝 0) (𝓝 p) := by
    change Tendsto (displacementLine p u) (𝓝 0) (𝓝 p)
    simpa only [displacementLine_zero] using (hasDerivAt_displacementLine p u).continuousAt.tendsto
  have h₀ : ∀ᶠ h in 𝓝 (0:ℝ), amplitude (S.continuedField p (h+x))=amplitude (S.continuedField p x) := by
    filter_upwards [R.translate hm hp,hd₀.eventually (R.regular_amplitude hp hd)] with h ht he
    rw [← ht.2 x]
    exact he
  have hs : Tendsto (fun s : ℝ ↦ s-x) (𝓝 x) (𝓝 0) := by
    have hs' : Continuous (fun s : ℝ ↦ s-x) := continuous_id.sub continuous_const
    simpa only [sub_self] using hs'.continuousAt.tendsto (x := x)
  exact (hs.eventually h₀).mono (fun s h ↦ by simpa only [sub_add_cancel] using h)

theorem RulingStrip.stationary_axis [ScalarJetAmplitude] {S : LiftedSection d} {U : Set (Space d)} {r : ℝ} (R : RulingStrip S U r)
    (hm : ∀ q ∈ S.domain, S.Maximizes q) (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q))
    {p : (Space d)} (hp : p ∈ U) : fderiv ℝ S.field p (S.axis p)=0 := by
  have hh := R.constant_line hm hc hp
  have hg := S.continuedField_germ (R.inside hp) hm hc
  have he : S.field ∘ displacementLine p (S.axialDirection p) =ᶠ[𝓝 (0:ℝ)] (fun _ ↦ S.continuedField p 0) :=
    hg.mono fun t ht ↦ ht.symm.trans (hh t 0)
  have hd := differentiableAlongLine ((S.smooth.contDiffAt (S.isOpen.mem_nhds (R.inside hp))).differentiableAt (by simp)) (S.axialDirection p)
  have hz := hd.unique ((hasDerivAt_const 0 (S.continuedField p 0)).congr_of_eventuallyEq he)
  change fderiv ℝ S.field p ((S.a p)⁻¹ • S.axis p)=0 at hz
  rw [map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (S.positive _ (R.inside hp)).ne')

theorem stationary_field_along_axis [ScalarJetAmplitude] (S : LiftedSection d) (hm : ∀ q ∈ S.domain, S.Maximizes q)
    (hc : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q)) {p : (Space d)} (hp : p ∈ S.domain) :
    fderiv ℝ S.field p (S.axis p)=0 := by
  let D := fun q ↦ fderiv ℝ S.field q (S.axis q)
  have hd : ContinuousOn D S.domain := (S.smooth.continuousOn_fderiv_of_isOpen S.isOpen (by simp)).clm_apply S.smoothAxis.continuousOn
  by_contra hn
  let V := S.domain ∩ D ⁻¹' ({0} : Set (Cubic d))ᶜ
  have hV : IsOpen V := hd.isOpen_inter_preimage S.isOpen isClosed_singleton.isOpen_compl
  obtain ⟨U,r,⟨q,hq⟩,hUV,R⟩ := S.exists_ruling_strip hV ⟨p,hp,hn⟩ inter_subset_left hm hc
  exact (hUV hq).2 (R.stationary_axis hm hc hq)

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem lifted_graph_through {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} {a : ℝ} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hQ : MidpointJetEquations Ω C) (he : ContDiffOn ℝ ∞ e Ω)
    (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a) (hu : ∀ q ∈ Ω, ‖e q‖=1)
    (hk : ∀ q ∈ Ω, K (C q) (e q) (e q)=a • e q) {p : (Space d)} (hp : p ∈ Ω) :
    ∃ S : LiftedSection d, S.field=C ∧ S.domain ⊆ Ω ∧ p ∈ S.domain ∧ S.axis p=e p ∧ ∀ q ∈ S.domain, S.Maximizes q := by
  obtain ⟨U,s,hU,hpU,hUΩ,hs,hline⟩ := maximizing_lines_on_strip hΩ hC hQ.quartic he ha hamp hu hk hp
  let v := e p
  let D := U ×ˢ ball (0:ℝ) s
  have hD : IsOpen D := hU.prod isOpen_ball
  have hpD : (p,(0:ℝ)) ∈ D := ⟨hpU,mem_ball_self hs⟩
  let Y := fun q : (Space d) × ℝ ↦ e q.1
  let F := fun q : (Space d) × ℝ ↦ q.1+q.2 • e q.1
  have hY : ContDiffOn ℝ ∞ Y D := he.comp contDiffOn_fst (fun q h ↦ hUΩ h.1)
  have hF : ContDiffOn ℝ ∞ F D := contDiffOn_fst.add (contDiffOn_snd.smul hY)
  let τ := transverseCoordinates p v
  let B := τ ⁻¹' D
  have hτ := contDiff_transverseCoordinates p v
  have hB : IsOpen B := hD.preimage hτ.continuous
  have hpB : p ∈ B := by change transverseCoordinates p v p ∈ D; rwa [transverseCoordinates_center]
  let X := F ∘ τ
  let test := Y ∘ τ
  have hX : ContDiffOn ℝ ∞ X B := hF.comp hτ.contDiffOn (fun _ h ↦ h)
  have ht : ContDiffOn ℝ ∞ test B := hY.comp hτ.contDiffOn (fun _ h ↦ h)
  have vel (y : (Space d)) (t : ℝ) : HasDerivAt (fun s ↦ F (y,s)) (e y) t := by
    simpa only [F,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (e y)).const_add y
  have hcent : fderiv ℝ X p=ContinuousLinearMap.id ℝ (Space d) := transverse_initial_derivative
    ((hF.contDiffAt (hD.mem_nhds hpD)).differentiableAt (by simp)) (Eventually.of_forall (fun y ↦ by simp [F])) (vel p 0)
  have hi : (fderiv ℝ X p).IsInvertible := hcent ▸ ⟨ContinuousLinearEquiv.refl ℝ (Space d),rfl⟩
  obtain ⟨V,r,hV,hpV,hrp,hr,hreg⟩ := smooth_spatial_inverse hB hX hpB hi
  let n := test ∘ r
  have hnen : ContDiffOn ℝ ∞ n V := ht.comp hr (fun q h ↦ (hreg q h).1)
  have hXp : X p=p := by simp [X,F,τ]
  rw [hXp] at hpV hrp
  have hn0 : n p=e p := by simp [n,test,Y,τ,hrp]
  have hdata (q : (Space d)) (hq : q ∈ V) : q ∈ Ω ∧ ‖n q‖=1 ∧ K (C q) (n q) (n q)=a • n q := by
    obtain ⟨hb,hx,_⟩ := hreg q hq
    have hs := hline _ hb.1 _ hb.2
    change X (r q) ∈ Ω ∧ K (C (X (r q))) (n q) (n q)=a • n q at hs
    rw [hx] at hs
    exact ⟨hs.1,hu _ (hUΩ hb.1),hs.2⟩
  have hv (q : (Space d)) (hq : q ∈ V) : sectionValue C n q=a := by
    simp only [sectionValue,(hdata q hq).2.2,real_inner_smul_left,real_inner_self_eq_norm_sq,(hdata q hq).2.1,one_pow,mul_one]
  have hlift (q : (Space d)) (hq : q ∈ V) : fderiv ℝ n q (n q)=liftStep (sectionValue C n q) (fderiv ℝ C q) (n q) := by
    rw [hv q hq,extremal_liftStep_zero hΩ hC hQ.quartic ha.ne' (fun x h ↦ (hamp x h).trans (abs_of_pos ha).symm)
      (hdata q hq).1 (hdata q hq).2.1 (hdata q hq).2.2]
    obtain ⟨hb,hx,hI⟩ := hreg q hq
    have hZ := (hF.contDiffAt (hD.mem_nhds hb)).differentiableAt (by simp)
    have hY' := (hY.contDiffAt (hD.mem_nhds hb)).differentiableAt (by simp)
    have hvx : fderiv ℝ X (r q) v=n q := transverse_axial_derivative (hu p hp) hZ (vel _ _)
    have htime : HasDerivAt (fun t ↦ Y ((τ (r q)).1,t)) 0 (τ (r q)).2 := hasDerivAt_const _ (e (τ (r q)).1)
    have hve : fderiv ℝ test (r q) v=0 := transverse_axial_derivative (hu p hp) hY' htime
    have hd := (hr.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
    have hDX := (hX.contDiffAt (hB.mem_nhds hb)).differentiableAt (by simp)
    have hid : HasFDerivAt (X ∘ r) (ContinuousLinearMap.id ℝ (Space d)) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq ((show ∀ᶠ y in 𝓝 q, y ∈ V from hV.mem_nhds hq).mono (fun y hy ↦ (hreg y hy).2.1))
    have hcomp := (hDX.hasFDerivAt.comp q hd.hasFDerivAt).unique hid
    have heq : fderiv ℝ r q (n q)=v := hI.injective ((congrArg (fun L : (Space d) →L[ℝ] (Space d) ↦ L (n q)) hcomp).trans hvx.symm)
    have hdT := (ht.contDiffAt (hB.mem_nhds hb)).differentiableAt (by simp)
    change fderiv ℝ (test ∘ r) q (n q)=0
    rw [(hdT.hasFDerivAt.comp q hd.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,heq,hve]
  have hVΩ : V ⊆ Ω := fun q h ↦ (hdata q h).1
  let S : LiftedSection d := ⟨V,C,n,hV,hC.mono hVΩ,hnen,hQ.mono hVΩ,fun q h ↦ (hdata q h).2.1,
    fun q h ↦ by rw [hv q h]; exact (hdata q h).2.2,fun q h ↦ (hv q h).symm ▸ ha,hlift⟩
  refine ⟨S,rfl,hVΩ,hpV,hn0,?_⟩
  intro q hq z hz
  change ⟪K (C q) z z,z⟫_ℝ ≤ sectionValue C n q
  rw [hv q hq,← hamp q (hVΩ hq),← directionProfile_apply]
  exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) _

theorem maximizing_graph_jet [ScalarJetAmplitude] {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} {a : ℝ} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hQ : MidpointJetEquations Ω C) (he : ContDiffOn ℝ ∞ e Ω)
    (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a) (hu : ∀ q ∈ Ω, ‖e q‖=1)
    (hk : ∀ q ∈ Ω, K (C q) (e q) (e q)=a • e q) (hc : ∀ q ∈ Ω, Nonempty (OrientedEndpointChart C q)) {p : (Space d)} (hp : p ∈ Ω) :
    fderiv ℝ C p (e p)=0 ∧ ∀ l, K (fderiv ℝ C p l) (e p) (e p)=0 := by
  obtain ⟨S,hf,hs,hpS,heq,hm⟩ := lifted_graph_through hΩ hC hQ he ha hamp hu hk hp
  have hc' : ∀ q ∈ S.domain, Nonempty (OrientedEndpointChart S.field q) := by rw [hf]; exact fun q h ↦ hc q (hs h)
  have H := S.stationary_field_along_axis hm hc' hpS
  have J := (S.weighted_ruling hpS hm).1
  rw [hf,heq] at H J
  exact ⟨H,J⟩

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

theorem maximizing_slice_jet [ScalarJetAmplitude] {Ω U : Set (Space d)} {C : (Space d) → Cubic d} {X n : (Space d) → (Space d)} {a : ℝ}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (hQ : MidpointJetEquations Ω C) (hc : ∀ q ∈ Ω, Nonempty (OrientedEndpointChart C q))
    (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a) (hU : IsOpen U)
    (hX : ContDiffOn ℝ ∞ X U) (hn : ContDiffOn ℝ ∞ n U)
    (hm : ∀ q ∈ U, X q ∈ Ω ∧ ‖n q‖=1 ∧ directionProfile (n q) (C (X q))=a)
    {p : (Space d)} (hp : p ∈ U) (hi : (fderiv ℝ X p).IsInvertible) :
    fderiv ℝ C (X p) (n p)=0 ∧ ∀ l, K (fderiv ℝ C (X p) l) (n p) (n p)=0 := by
  obtain ⟨V,r,hV,hpV,hrp,hr,hsol⟩ := smooth_spatial_inverse hU hX hp hi
  let e := n ∘ r
  have he : ContDiffOn ℝ ∞ e V := hn.comp hr (fun q h ↦ (hsol q h).1)
  have h (q : (Space d)) (hq : q ∈ V) : q ∈ Ω ∧ ‖e q‖=1 ∧ directionProfile (e q) (C q)=a := by
    obtain ⟨hu,hx,_⟩ := hsol q hq
    have H := hm (r q) hu
    rwa [hx] at H
  have hVΩ : V ⊆ Ω := fun q hq ↦ (h q hq).1
  have hk (q : (Space d)) (hq : q ∈ V) := critical_of_fixed_maximum ha (hamp q (hVΩ hq)) (h q hq).2.1 (h q hq).2.2
  have H := maximizing_graph_jet hV (hC.mono hVΩ) (hQ.mono hVΩ) he ha (fun q h ↦ hamp q (hVΩ h))
    (fun q hq ↦ (h q hq).2.1) hk (fun q hq ↦ hc q (hVΩ hq)) hpV
  simpa only [e,Function.comp_apply,hrp] using H

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def selectionBlock (v : E) (L : E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  ((ContinuousLinearMap.fst ℝ E ℝ)+(ContinuousLinearMap.snd ℝ E ℝ).smulRight v).prod (L.comp (.fst ℝ E ℝ))

theorem selectionBlock_invertible {v : E} {L : E →L[ℝ] ℝ} (h : L v≠0) : (selectionBlock v L).IsInvertible := by
  let B := selectionBlock v L
  have hs : Function.Surjective B := by
    rintro ⟨u,t⟩
    let k := (L u-t)/(L v)
    refine ⟨(u-k • v,k),Prod.ext ?_ ?_⟩
    · change u-k • v+k • v=u; abel
    · change L (u-k • v)=t
      rw [map_sub,map_smul,smul_eq_mul]
      dsimp only [k]
      field_simp
      ring
  let e := (LinearEquiv.ofBijective B.toLinearMap ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩).toContinuousLinearEquiv
  exact ⟨e,ContinuousLinearMap.ext (fun _ ↦ rfl)⟩

theorem derivative_initial_motion {p v : E} {X : E × ℝ → E} (hX : DifferentiableAt ℝ X (p,0))
    (hinit : ∀ᶠ y in 𝓝 p, X (y,0)=y) (hvel : HasDerivAt (fun t ↦ X (p,t)) v 0) (z : E × ℝ) :
    fderiv ℝ X (p,0) z=z.1+z.2 • v := by
  let B := fderiv ℝ X (p,0)
  have hl := hX.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (0:ℝ))
  have hi : HasFDerivAt (fun y ↦ X (y,0)) (ContinuousLinearMap.id ℝ E) p := (hasFDerivAt_id p).congr_of_eventuallyEq hinit
  have hf (x : E) : B (x,0)=x := congrArg (fun L : E →L[ℝ] E ↦ L x) (hl.unique hi)
  have hr : B (0,1)=v := (hX.hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_const (0:ℝ) p).prodMk (hasDerivAt_id (0:ℝ)))).unique hvel
  change B z=_
  have hs : z=(z.1,0)+z.2 • ((0,1) : E × ℝ) := by ext <;> simp
  calc
    B z=B ((z.1,0)+z.2 • ((0,1) : E × ℝ)) := congrArg B hs
    _ = _ := by rw [map_add,map_smul,hf,hr]

theorem transverse_scalar_coordinates {p v : E} {X : E × ℝ → E} {f : E → Z} (L : Z →L[ℝ] ℝ)
    (hX : DifferentiableAt ℝ X (p,0)) (hf : DifferentiableAt ℝ f p)
    (hinit : ∀ᶠ y in 𝓝 p, X (y,0)=y) (hvel : HasDerivAt (fun t ↦ X (p,t)) v 0)
    (hv : L (fderiv ℝ f p v)≠0) : (fderiv ℝ (fun q : E × ℝ ↦ (X q,L (f q.1))) (p,0)).IsInvertible := by
  let M := L.comp (fderiv ℝ f p)
  have h := hX.hasFDerivAt.prodMk ((L.hasFDerivAt.comp p hf.hasFDerivAt).comp (p,(0:ℝ)) hasFDerivAt_fst)
  have he : fderiv ℝ (fun q : E × ℝ ↦ (X q,L (f q.1))) (p,0)=selectionBlock v M := by
    change HasFDerivAt (fun q : E × ℝ ↦ (X q,L (f q.1))) _ _ at h
    rw [h.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    exact Prod.ext (derivative_initial_motion hX hinit hvel z) rfl
  rw [he]
  exact selectionBlock_invertible hv

def derivativeRank (f : E → Z) (p : E) := Module.finrank ℝ (fderiv ℝ f p).toLinearMap.range

theorem strict_rank_on_slice {L : Z →L[ℝ] ℝ} {A B : E →L[ℝ] Z} {v : E} (hv : L (A v)≠0)
    (hab : B.toLinearMap.range ≤ A.toLinearMap.range) (hz : ∀ w, L (B w)=0) :
    Module.finrank ℝ B.toLinearMap.range< Module.finrank ℝ A.toLinearMap.range := by
  apply Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hab ?_)
  intro he
  obtain ⟨w,hw⟩ := (show A v ∈ B.toLinearMap.range from he ▸ ⟨v,rfl⟩)
  exact hv (hw ▸ hz w)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem selection_rank_drop {W : Set E} (hW : IsOpen W) {f : E → Z} (hf : ContDiffOn ℝ ∞ f W)
    {O : Set (E × ℝ)} (hO : IsOpen O) {X : E × ℝ → E} (hX : ContDiffOn ℝ ∞ X O)
    {p v : E} (hp : p ∈ W) (hpO : (p,0) ∈ O) (hinit : ∀ᶠ y in 𝓝 p, X (y,0)=y)
    (hvel : HasDerivAt (fun t ↦ X (p,t)) v 0) (hne : fderiv ℝ f p v≠0)
    {k : ℕ} (hrank : ∀ y ∈ W, derivativeRank f y≤ k)
    {R : E → Z → Prop} (hmove : ∀ q ∈ O, R (X q) (f q.1)) :
    ∃ (U : Set E) (g : E → Z), IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ y ∈ U, R y (g y) ∧ derivativeRank g y< k := by
  let w := fderiv ℝ f p v
  let L : Z →L[ℝ] ℝ := innerSL ℝ w
  have hw : L (fderiv ℝ f p v)≠0 := by
    change ⟪w,w⟫_ℝ≠0
    exact inner_self_ne_zero.mpr hne
  let c := L (f p)
  let D := W ∩ (fun y ↦ L (fderiv ℝ f y v)) ⁻¹' ({0} : Set ℝ)ᶜ
  have hD : IsOpen D := (L.continuous.comp_continuousOn ((hf.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const)).isOpen_inter_preimage hW isClosed_singleton.isOpen_compl
  let B := O ∩ (Prod.fst : E × ℝ → E) ⁻¹' D
  have hB : IsOpen B := hO.inter (hD.preimage continuous_fst)
  have hpB : (p,(0:ℝ)) ∈ B := ⟨hpO,hp,hw⟩
  let M := fun q : E × ℝ ↦ (X q,L (f q.1))
  have hBmap : MapsTo (Prod.fst : E × ℝ → E) B W := fun _ h ↦ h.2.1
  have hM : ContDiffOn ℝ ∞ M B := (hX.mono inter_subset_left).prodMk (L.contDiff.comp_contDiffOn (hf.comp contDiffOn_fst hBmap))
  have hi := transverse_scalar_coordinates L ((hX.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp))
    ((hf.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)) hinit hvel hw
  obtain ⟨V,r,hV,hmV,_,hr,hsol⟩ := smooth_spatial_inverse hB hM hpB hi
  let I := fun y : E ↦ (y,c)
  have hI : ContDiff ℝ ∞ I := contDiff_id.prodMk contDiff_const
  let U := W ∩ I ⁻¹' V
  have hU : IsOpen U := hW.inter (hV.preimage hI.continuous)
  have hm0 : M (p,0)=I p := Prod.ext hinit.self_of_nhds rfl
  have hpU : p ∈ U := ⟨hp,by change I p ∈ V; rwa [← hm0]⟩
  let q := r ∘ I
  let y := fun x ↦ (q x).1
  have hq : ContDiffOn ℝ ∞ q U := hr.comp hI.contDiffOn (fun _ h ↦ h.2)
  have hy : ContDiffOn ℝ ∞ y U := hq.fst
  have hyD (x : E) (hx : x ∈ U) : y x ∈ D := (hsol (I x) hx.2).1.2
  let g := f ∘ y
  have hg : ContDiffOn ℝ ∞ g U := hf.comp hy (fun x hx ↦ (hyD x hx).1)
  have he (x : E) (hx : x ∈ U) : M (q x)=I x := (hsol _ hx.2).2.1
  have hlevel (x : E) (hx : x ∈ U) : L (g x)=c := congrArg Prod.snd (he x hx)
  refine ⟨U,g,hU,hpU,inter_subset_left,hg,?_⟩
  intro x hx
  have hXeq : X (q x)=x := congrArg Prod.fst (he x hx)
  have hrel := hmove (q x) (hsol _ hx.2).1.1
  rw [hXeq] at hrel
  refine ⟨hrel,?_⟩
  have hyw := (hyD x hx).1
  have hDf := (hf.contDiffAt (hW.mem_nhds hyw)).differentiableAt (by simp)
  have hDy := (hy.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hDg : fderiv ℝ g x=(fderiv ℝ f (y x)).comp (fderiv ℝ y x) := (hDf.hasFDerivAt.comp x hDy.hasFDerivAt).fderiv
  have hrange : (fderiv ℝ g x).toLinearMap.range ≤ (fderiv ℝ f (y x)).toLinearMap.range := by
    rintro z ⟨u,rfl⟩
    exact ⟨fderiv ℝ y x u,by rw [hDg]; rfl⟩
  have hconst : L ∘ g =ᶠ[𝓝 x] (fun _ ↦ c) := (show ∀ᶠ x' in 𝓝 x, x' ∈ U from hU.mem_nhds hx).mono (fun z hz ↦ hlevel z hz)
  have hder := ((L.hasFDerivAt.comp x ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).unique
    ((hasFDerivAt_const c x).congr_of_eventuallyEq hconst))
  exact (strict_rank_on_slice (hyD x hx).2 hrange (fun u ↦ congrArg (fun D : E →L[ℝ] ℝ ↦ D u) hder)).trans_le (hrank _ hyw)

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

theorem fixed_test_motion [ScalarJetAmplitude] {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {e : (Space d) → (Space d)} {a : ℝ} (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ ∞ C Ω) (hQ : MidpointJetEquations Ω C) (hc : ∀ q ∈ Ω, Nonempty (OrientedEndpointChart C q))
    (he : ContDiffOn ℝ ∞ e Ω) (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a)
    (hm : ∀ y ∈ Ω, ‖e y‖=1 ∧ directionProfile (e y) (C y)=a) {p : (Space d)} (hp : p ∈ Ω) (l : (Space d)) :
    ∃ (O : Set ((Space d) × ℝ)) (X : (Space d) × ℝ → (Space d)), IsOpen O ∧ (p,0) ∈ O ∧ ContDiffOn ℝ ∞ X O ∧
      (∀ᶠ y in 𝓝 p, X (y,0)=y) ∧ HasDerivAt (fun t ↦ X (p,t)) (transport (C p) (e p) a l) 0 ∧
      ∀ q ∈ O, X q ∈ Ω ∧ ‖e q.1‖=1 ∧ directionProfile (e q.1) (C (X q))=a := by
  let D := Ω ×ˢ (univ : Set (Space d))
  let i := fun y : (Space d) ↦ (y,e y)
  have hi : ContDiffOn ℝ ∞ i Ω := contDiffOn_id.prodMk he
  obtain ⟨B,F,hB,hpB,hF,hrange,hstart,hd⟩ := smooth_local_flow (hΩ.prod isOpen_univ) (smooth_phaseVector hΩ hC l)
    (show i p ∈ D from ⟨hp,trivial⟩)
  let I := fun q : (Space d) × ℝ ↦ (i q.1,q.2)
  let W := Ω ×ˢ (univ : Set ℝ)
  have hW : IsOpen W := hΩ.prod isOpen_univ
  have hi' : ContDiffOn ℝ ∞ I W := (hi.comp contDiffOn_fst (fun q (h : q ∈ W) ↦ h.1)).prodMk contDiffOn_snd
  let O := W ∩ I ⁻¹' B
  have hO : IsOpen O := hi'.continuousOn.isOpen_inter_preimage hW hB
  have hpO : (p,(0:ℝ)) ∈ O := ⟨⟨hp,trivial⟩,hpB⟩
  let γ := F ∘ I
  let X := fun q ↦ (γ q).1
  let n := fun q ↦ (γ q).2
  have hγ : ContDiffOn ℝ ∞ γ O := hF.comp (hi'.mono inter_subset_left) (fun q h ↦ h.2)
  have hX : ContDiffOn ℝ ∞ X O := hγ.fst
  have hn : ContDiffOn ℝ ∞ n O := hγ.snd
  have h₀ (y : (Space d)) (hy : (y,(0:ℝ)) ∈ O) : γ (y,0)=i y := hstart _ hy.2
  have htime (q : (Space d) × ℝ) (hq : q ∈ O) : HasDerivAt (fun t ↦ γ (q.1,t)) (phaseVector C l (γ q)) q.2 := hd _ hq.2
  let J := fun q ↦ (fderiv ℝ X q).comp (.inl ℝ (Space d) ℝ)
  have hJ : ContinuousOn J O := (hX.continuousOn_fderiv_of_isOpen hO (by simp)).clm_comp continuousOn_const
  have hinitial : ∀ᶠ y in 𝓝 p, X (y,0)=y := by
    have hy : ∀ᶠ y in 𝓝 p, (y,(0:ℝ)) ∈ O := (continuous_id.prodMk continuous_const).continuousAt (hO.mem_nhds hpO)
    exact hy.mono (fun y h ↦ congrArg Prod.fst (h₀ y h))
  have hj₀ : J (p,0)=ContinuousLinearMap.id ℝ (Space d) := by
    have hid : HasFDerivAt (fun y ↦ X (y,0)) (ContinuousLinearMap.id ℝ (Space d)) p := (hasFDerivAt_id p).congr_of_eventuallyEq hinitial
    have hcomp := ((hX.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p (0:ℝ))
    exact hcomp.unique hid
  let N := O ∩ J ⁻¹' {A : (Space d) →L[ℝ] (Space d) | A.IsInvertible}
  have hN : IsOpen N := hJ.isOpen_inter_preimage hO ContinuousLinearEquiv.isOpen
  have hpN : (p,(0:ℝ)) ∈ N := ⟨hpO,by change (J (p,0)).IsInvertible; rw [hj₀]; exact ⟨ContinuousLinearEquiv.refl ℝ (Space d),rfl⟩⟩
  obtain ⟨M,hM,L,hL,hmL⟩ := mem_nhds_prod_iff.mp (hN.mem_nhds hpN)
  obtain ⟨U,hUM,hU,hpU⟩ := _root_.mem_nhds_iff.mp hM
  obtain ⟨r,hr,hrL⟩ := Metric.mem_nhds_iff.mp hL
  let V := ball (0:ℝ) r
  have hv₀ : (0:ℝ) ∈ V := mem_ball_self hr
  have hsub : U ×ˢ V ⊆ N := (prod_mono hUM hrL).trans hmL
  have hgood (y : (Space d)) (hy : y ∈ U) (s : ℝ) (hs : s ∈ V) : X (y,s) ∈ Ω ∧ ‖n (y,s)‖=1 ∧ directionProfile (n (y,s)) (C (X (y,s)))=a := by
    have hb (t : ℝ) (ht : t ∈ V) := (hsub (show (y,t) ∈ U ×ˢ V from ⟨hy,ht⟩)).1
    have hbase := h₀ y (hb 0 hv₀)
    have hprops := hm y (hb 0 hv₀).1.1
    have H := phase_invariants hΩ hC hQ.quartic l isOpen_ball (convex_ball _ _).isPreconnected hv₀
      (γ := fun t ↦ γ (y,t)) (fun t ht ↦ (hrange (hb t ht).2).1) (fun t ht ↦ htime _ (hb t ht))
      (by rw [hbase]; exact hprops.1) s hs
    exact ⟨(hrange (hb s hs).2).1,H.1,H.2.trans (by rw [hbase]; exact hprops.2)⟩
  have dj (y : (Space d)) (hy : y ∈ U) (s : ℝ) (hs : s ∈ V) : HasDerivAt (fun t ↦ n (y,t)) 0 s := by
    have hentry (q : (Space d)) (hq : q ∈ U) := hsub (show (q,s) ∈ U ×ˢ V from ⟨hq,hs⟩)
    have hI : ContDiff ℝ ∞ (fun q : (Space d) ↦ (q,s)) := contDiff_id.prodMk contDiff_const
    have hmap : MapsTo (fun q : (Space d) ↦ (q,s)) U O := fun q hq ↦ (hentry q hq).1
    have hdiff := ((hX.contDiffAt (hO.mem_nhds (hentry y hy).1)).differentiableAt (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s)
    have hi' : (fderiv ℝ (fun q ↦ X (q,s)) y).IsInvertible := by
      change HasFDerivAt (fun q ↦ X (q,s)) _ _ at hdiff
      rw [hdiff.fderiv]; exact (hentry y hy).2
    obtain ⟨h₁,h₂⟩ := maximizing_slice_jet hΩ hC hQ hc ha hamp hU (hX.comp hI.contDiffOn hmap) (hn.comp hI.contDiffOn hmap)
      (fun q hq ↦ hgood q hq s hs) hy hi'
    have hv := hasDerivAt_second_projection (htime (y,s) (hentry y hy).1)
    have hz : correction (C (X (y,s))) (fderiv ℝ C (X (y,s))) (n (y,s)) (directionProfile (n (y,s)) (C (X (y,s)))) l=0 := correction_of_zero (c := C (X (y,s))) h₁ h₂ (directionProfile (n (y,s)) (C (X (y,s)))) l
    change HasDerivAt (fun t ↦ n (y,t)) ((-1/3:ℝ) • (⟪n (y,s),n (y,s)⟫_ℝ • correction (C (X (y,s))) (fderiv ℝ C (X (y,s))) (n (y,s)) (directionProfile (n (y,s)) (C (X (y,s)))) l-⟪n (y,s),correction (C (X (y,s))) (fderiv ℝ C (X (y,s))) (n (y,s)) (directionProfile (n (y,s)) (C (X (y,s)))) l⟫_ℝ • n (y,s))) s at hv
    simpa only [hz,smul_zero,inner_zero_right,zero_smul,sub_zero] using hv
  have fixed (y : (Space d)) (hy : y ∈ U) (s : ℝ) (hs : s ∈ V) : n (y,s)=e y := by
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht ↦ (dj y hy t ht).differentiableAt.differentiableWithinAt) (fun {t} ht ↦ (dj y hy t ht).deriv) hs hv₀
    exact H.trans (congrArg Prod.snd (h₀ y (hsub ⟨hy,hv₀⟩).1))
  refine ⟨U ×ˢ V,X,hU.prod isOpen_ball,⟨hpU,hv₀⟩,hX.mono (hsub.trans inter_subset_left),hinitial,?_,?_⟩
  · have H := hasDerivAt_first_projection (htime (p,0) hpO)
    rw [h₀ p hpO] at H
    change HasDerivAt (fun t ↦ X (p,t)) (transport (C p) (e p) (directionProfile (e p) (C p)) l) 0 at H
    rwa [(hm p hp).2] at H
  · rintro ⟨y,s⟩ ⟨hy,hs⟩
    have H := hgood y hy s hs
    rwa [fixed y hy s hs] at H

end EuclideanMidpointRigidity.Horizontal

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem Horizontal.transport_eigen {c : (Cubic d)} {h v : (Space d)} {a b : ℝ} (he : K c h v=b • v) :
    Horizontal.transport c h a v=((2*b+a)*(10*b-2*a)) • v := by
  simp only [transport,tenShift,doubleShift,K_add_right,K_smul_right,he,smul_add,smul_smul]
  module

theorem exists_horizontal_patch [ScalarJetAmplitude] {Ω : Set (Space d)} {C : (Space d) → (Cubic d)} {a : ℝ} (hΩ : IsOpen Ω) (hn : Ω.Nonempty)
    (hC : ContDiffOn ℝ ∞ C Ω) (hQ : MidpointJetEquations Ω C) (hc : ∀ q ∈ Ω, Nonempty (OrientedEndpointChart C q))
    (ha : 0< a) (hamp : ∀ q ∈ Ω, amplitude (C q)=a) :
    ∃ S : LiftedSection d, S.field=C ∧ S.domain.Nonempty ∧ S.domain ⊆ Ω ∧ HorizontalPatch S := by
  classical
  let P := fun k : ℕ ↦ ∃ (U : Set (Space d)) (e : (Space d) → (Space d)), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ω ∧ ContDiffOn ℝ ∞ e U ∧
    ∀ y ∈ U, (‖e y‖=1 ∧ directionProfile (e y) (C y)=a) ∧ derivativeRank e y≤ k
  have hP : ∃ k, P k := by
    obtain ⟨U,e,hU,hne,hs,he,hm⟩ := smooth_maximizing_direction_on_subpatch hΩ hn hC (fun q h ↦ (hamp q h).symm ▸ ha)
    exact ⟨Module.finrank ℝ (Space d),U,e,hU,hne,hs,he,fun y hy ↦ ⟨⟨(hm y hy).1,(hm y hy).2.trans (hamp y (hs hy))⟩,Submodule.finrank_le _⟩⟩
  let k := Nat.find hP
  obtain ⟨U,e,hU,hne,hs,he,H⟩ := Nat.find_spec hP
  have hm (q : (Space d)) (hq : q ∈ U) := (H q hq).1
  have hh (p : (Space d)) (hp : p ∈ U) (l : (Space d)) : fderiv ℝ e p (Horizontal.transport (C p) (e p) a l)=0 := by
    by_contra hbad
    obtain ⟨O,X,hO,hpO,hX,h₀,hv,hmove⟩ := Horizontal.fixed_test_motion hU (hC.mono hs) (hQ.mono hs)
      (fun q h ↦ hc q (hs h)) he ha (fun q h ↦ hamp q (hs h)) hm hp l
    let R := fun (q z : (Space d)) ↦ q ∈ U ∧ ‖z‖=1 ∧ directionProfile z (C q)=a
    obtain ⟨V,g,hV,hpV,hVU,hg,hr⟩ := selection_rank_drop (R := R) hU he hO hX hp hpO h₀ hv hbad
      (fun q hq ↦ (H q hq).2) hmove
    have hk : 0< k := Nat.zero_le _ |>.trans_lt (hr p hpV).2
    have hnew : P (k-1) := ⟨V,g,hV,⟨p,hpV⟩,hVU.trans hs,hg,fun q hq ↦ ⟨(hr q hq).1.2,Nat.le_pred_of_lt (hr q hq).2⟩⟩
    have hle : k≤ k-1 := Nat.find_min' hP hnew
    omega
  have hk (q : (Space d)) (hq : q ∈ U) := critical_of_fixed_maximum ha (hamp q (hs hq)) (hm q hq).1 (hm q hq).2
  have hv (q : (Space d)) (hq : q ∈ U) : sectionValue C e q=a :=
    (directionProfile_apply (e q) (C q)).symm.trans (hm q hq).2
  have hlift (q : (Space d)) (hq : q ∈ U) : fderiv ℝ e q (e q)=liftStep (sectionValue C e q) (fderiv ℝ C q) (e q) := by
    rw [hv q hq,extremal_liftStep_zero hΩ hC hQ.quartic ha.ne' (fun x h ↦ (hamp x h).trans (abs_of_pos ha).symm)
      (hs hq) (hm q hq).1 (hk q hq)]
    have h := hh q hq (e q)
    rw [Horizontal.transport_eigen (hk q hq),map_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (by apply mul_ne_zero <;> nlinarith)
  let S : LiftedSection d := ⟨U,C,e,hU,hC.mono hs,he,hQ.mono hs,fun q h ↦ (hm q h).1,
    fun q h ↦ by rw [hv q h]; exact hk q h,fun q h ↦ (hv q h).symm ▸ ha,hlift⟩
  refine ⟨S,rfl,hne,hs,⟨?_,fun q h ↦ hc q (hs h),?_⟩⟩
  · intro q hq z hz
    change ⟪K (C q) z z,z⟫_ℝ ≤ sectionValue C e q
    rw [hv q hq,← hamp q (hs hq),← directionProfile_apply]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hz]) _
  · intro q hq l
    change fderiv ℝ e q (Horizontal.transport (C q) (e q) (sectionValue C e q) l)=0
    rw [hv q hq]; exact hh q hq l

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)
include H

end HorizontalPatch
end EuclideanMidpointRigidity

end
end



theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1.H3 := by
  intro scalar d U C a hU nonempty smooth jets charts positive level
  letI : EuclideanMidpointRigidity.ScalarJetAmplitude := scalar
  exact EuclideanMidpointRigidity.exists_horizontal_patch hU nonempty smooth jets charts positive level
