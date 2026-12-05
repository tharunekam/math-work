import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1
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

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

end EuclideanMidpointRigidity
end
end

section

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace EuclideanMidpointRigidity

variable {d : ℕ}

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
variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem local_inverse_comparison {f : X → Y} {g : X → Z} {p : X} (hf : ContDiffAt ℝ ∞ f p)
    (hreg : (fderiv ℝ f p).IsInvertible) (hg : ContDiffAt ℝ ∞ g p) :
    ∃ K : ℝ, 0≤ K ∧ ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, ‖g x-g y‖≤ K*‖f x-f y‖ := by
  obtain ⟨e,he⟩ := hreg
  have hd : HasFDerivAt f (e : X →L[ℝ] Y) p := he ▸ (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞)≠0 := by simp
  let Φ := hf.toOpenPartialHomeomorph f hd hn
  let G := hf.localInverse hd hn
  have hp : p ∈ Φ.source := hf.mem_toOpenPartialHomeomorph_source hd hn
  have hG : ContDiffAt ℝ ∞ G (f p) := hf.to_localInverse hd hn
  have hGp : G (f p)=p := hf.localInverse_apply_image hd hn
  have hgg : ContDiffAt ℝ ∞ (g ∘ G) (f p) := (hGp ▸ hg).comp _ hG
  obtain ⟨K,U,hU,hL⟩ := (hgg.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  refine ⟨K,K.coe_nonneg,Φ.source ∩ f ⁻¹' U,inter_mem (Φ.open_source.mem_nhds hp) (hf.continuousAt hU),?_⟩
  intro x hx y hy
  have ex : G (f x)=x := Φ.left_inv hx.1
  have ey : G (f y)=y := Φ.left_inv hy.1
  simpa only [Function.comp_apply,ex,ey] using (lipschitzOnWith_iff_norm_sub_le.mp hL) hx.2 hy.2

theorem inverse_derivative_comparison {f : X → Y} {p : X} (hf : ContDiff ℝ ∞ f)
    (hreg : (fderiv ℝ f p).IsInvertible) (b : Y) :
    ∃ K : ℝ, 0≤ K ∧ ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
      ‖(fderiv ℝ f x).inverse b-(fderiv ℝ f y).inverse b‖≤ K*‖f x-f y‖ := by
  apply local_inverse_comparison hf.contDiffAt hreg
  exact (hreg.contDiffAt_map_inverse.comp p (hf.fderiv_right (by simp)).contDiffAt).clm_apply contDiffAt_const

end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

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
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace directions

end directions
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.directions
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem directional_apply {A : E → F →L[ℝ] G} {v : E → F} {p : E}
    (hA : DifferentiableAt ℝ A p) (hv : DifferentiableAt ℝ v p) (w : E) :
    directional (fun x ↦ A x (v x)) w p=directional A w p (v p)+A p (directional v w p) := by
  simp only [directional,fderiv_clm_apply hA hv,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

end EuclideanMidpointRigidity.directions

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

theorem contDiff_dirichletInput (G : (C(I,F)) →L[ℝ] (C(I,E))) (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) :
    ContDiff ℝ ∞ (dirichletInput G f) :=
  contDiff_id.sub (G.contDiff.comp (postcomp_contDiff f hf))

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

theorem jetEntry_swap₂ (J : (Space d) →L[ℝ] (Cubic d)) (l i j k : (Space d)) : jetEntry J l i j k=jetEntry J l i k j :=
  cubicEntry_swap₂ _ _ _ _

def row31 {V : Type*} (F : V → V → V → V → ℝ) (a b : V) :=
  F a a a b+F a a b a+F a b a a+F b a a a

theorem row31_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} (hE : ∀ z, obstruction c J z=0) (o a b : (Space d)) :
    row31 (term c J o) a b=0 := by
  have h := row211_zero hE o a a b
  dsimp only [row211,row31] at h ⊢
  linear_combination h/3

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

theorem pathForceDerivative_apply (f : C(E,F)) (hf : ContDiff ℝ ∞ (f : E → F)) (y h : (C(I,E))) (t : I) :
    pathForceDerivative f hf y h t=fderiv ℝ (f : E → F) (y t) (h t) := rfl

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
def linearForce (q : ((Space d) × (Space d))) : (PhaseCurve d) →L[ℝ] (AccelerationCurve d) := pathForceDerivative F.force F.smoothForce (F.phase q)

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

end RealizedChord
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity

namespace SmoothEndpointFamily
variable {d : ℕ} {C : Space d → Cubic d} {σ r : ℝ} {p : Space d} (F : SmoothEndpointFamily C σ p r)

def translationPhase (b : (Space d)) : (PhaseCurve d) := ContinuousMap.const UnitInterval (b,0)
end SmoothEndpointFamily
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.SmoothEndpointFamily
variable {d : ℕ} {C : Space d → Cubic d} {σ r : ℝ} {p : Space d} (F : SmoothEndpointFamily C σ p r)

def shiftPath (q : ((Space d) × (Space d))) (v : (Space d)) : (PhaseCurve d) := F.phase q+translationPhase v
def shiftJacobian (q : ((Space d) × (Space d))) (v : (Space d)) : (PhaseCurve d) →L[ℝ] (PhaseCurve d) := fderiv ℝ (dirichletInput greenOperator F.force) (F.shiftPath q v)
def shiftResponse (q : ((Space d) × (Space d))) (v : (Space d)) (j : ((Space d) × (Space d))) : (PhaseCurve d) := (F.shiftJacobian q v).inverse (affinePhaseMap j)

theorem shiftPath_apply (q : ((Space d) × (Space d))) (v : (Space d)) (t : UnitInterval) : F.shiftPath q v t=F.phase q t+(v,0) := rfl

theorem continuous_shiftPath (q : ((Space d) × (Space d))) : Continuous (F.shiftPath q) := by
  have ht : Continuous (translationPhase (d := d)) := by
    change Continuous (fun v : (Space d) ↦ ContinuousMap.const UnitInterval (v,(0:(Space d))))
    fun_prop
  exact continuous_const.add ht

@[simp] theorem shiftPath_zero (q : ((Space d) × (Space d))) : F.shiftPath q 0=F.phase q := by
  ext t : 1; rw [F.shiftPath_apply]; simp

theorem continuous_shiftJacobian (q : ((Space d) × (Space d))) : Continuous (F.shiftJacobian q) :=
  ((contDiff_dirichletInput greenOperator F.force F.smoothForce).continuous_fderiv (by simp)).comp (F.continuous_shiftPath q)

theorem shiftJacobian_zero {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) : (F.shiftJacobian q 0).IsInvertible := by
  change (fderiv ℝ _ (F.shiftPath q 0)).IsInvertible
  rw [F.shiftPath_zero]
  exact F.regular q hq

theorem eventually_shift_regular {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) : ∀ᶠ v in 𝓝 (0:(Space d)), (F.shiftJacobian q v).IsInvertible :=
  (F.continuous_shiftJacobian q).continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds (F.shiftJacobian_zero hq))

theorem continuousAt_shiftInverse {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) :
    ContinuousAt (fun v ↦ (F.shiftJacobian q v).inverse) 0 :=
  ((F.shiftJacobian_zero hq).contDiffAt_map_inverse (n := (∞ : WithTop ℕ∞))).continuousAt.comp (F.continuous_shiftJacobian q).continuousAt

theorem shiftResponse_zero {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (j : ((Space d) × (Space d))) : F.shiftResponse q 0 j=F.variation q j := by
  apply (F.shiftJacobian_zero hq).injective
  rw [shiftResponse,(F.shiftJacobian_zero hq).self_apply_inverse]
  have h := F.variation_equation hq j
  change affinePhaseMap j=fderiv ℝ (dirichletInput greenOperator F.force) (F.shiftPath q 0) (F.variation q j)
  rw [F.shiftPath_zero,dirichletInput_derivative]
  change _=F.variation q j-greenOperator (F.linearForce q (F.variation q j))
  exact (sub_eq_iff_eq_add.mpr h).symm

theorem eventually_force_germ {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) :
    ∀ᶠ v in 𝓝 (0:(Space d)), ∀ t : UnitInterval, (F.force : ((Space d) × (Space d)) → (Space d)) =ᶠ[𝓝 (F.shiftPath q v t)] geodesicForce C σ := by
  let U := interior {z : ((Space d) × (Space d)) | F.force z=geodesicForce C σ z}
  have hU : range (F.phase q) ⊆ U := by
    rintro _ ⟨t,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (F.forceGerm q hq t)
  have hn : Tendsto (F.shiftPath q) (𝓝 0) (𝓝 (F.phase q)) := F.shiftPath_zero q ▸ (F.continuous_shiftPath q).continuousAt
  filter_upwards [hn (ContinuousMap.eventually_range_subset isOpen_interior hU)] with v hv
  exact fun t ↦ mem_interior_iff_mem_nhds.mp (hv (mem_range_self t))

theorem shifted_comparison {q : ((Space d) × (Space d))} (hq : q ∈ F.domain) (j : ((Space d) × (Space d))) :
    ∃ K : ℝ, 0≤ K ∧ ∀ᶠ v in 𝓝 (0:(Space d)),
      ‖F.shiftResponse q v j-F.variation (q+(v,v)) j‖≤
        K*‖F.force.comp (F.shiftPath q v)-F.force.comp (F.phase q)‖ := by
  let f := dirichletInput greenOperator F.force
  obtain ⟨K,hK,U,hU,hb⟩ := inverse_derivative_comparison (contDiff_dirichletInput greenOperator F.force F.smoothForce) (F.regular q hq) (affinePhaseMap j)
  let q' := fun v : (Space d) ↦ q+(v,v)
  have hq' : Continuous q' := continuous_const.add (continuous_id.prodMk continuous_id)
  have h₀ : q' 0=q := by simp [q']
  have ht : Tendsto (F.shiftPath q) (𝓝 0) (𝓝 (F.phase q)) := F.shiftPath_zero q ▸ (F.continuous_shiftPath q).continuousAt
  have ha : Tendsto q' (𝓝 0) (𝓝 q) := h₀ ▸ hq'.continuousAt
  have hs := (F.smooth.continuousOn.continuousAt (F.isOpen.mem_nhds hq)).tendsto.comp ha
  refine ⟨K*‖(greenOperator : (AccelerationCurve d) →L[ℝ] (PhaseCurve d))‖,mul_nonneg hK (ContinuousLinearMap.opNorm_nonneg _),?_⟩
  filter_upwards [ht hU,hs hU,ha (F.isOpen.mem_nhds hq)] with v hv hw hd
  have he (y : ((Space d) × (Space d))) (hy : y ∈ F.domain) : f (F.phase y)=affinePhaseMap y := sub_eq_iff_eq_add.mpr (F.equation y hy)
  have hv' : f (F.shiftPath q v)-f (F.phase (q' v))= -greenOperator (F.force.comp (F.shiftPath q v)-F.force.comp (F.phase q)) := by
    rw [he _ hd,map_sub]
    change F.phase q+translationPhase v-greenOperator _-affinePhaseMap (q+(v,v))=_
    rw [map_add,affinePhaseMap_apply (v,v),affinePhase_diagonal]
    change F.phase q+translationPhase v-_-((affinePhase q.1 q.2)+translationPhase v)=_
    linear_combination (norm := abel) F.equation q hq
  have hh := hb _ hv _ hw
  change ‖F.shiftResponse q v j-(fderiv ℝ f (F.phase (q' v))).inverse (affinePhaseMap j)‖≤ K*‖f (F.shiftPath q v)-f (F.phase (q' v))‖ at hh
  have hx : (fderiv ℝ f (F.phase (q' v))).inverse (affinePhaseMap j)=F.variation (q' v) j := by
    rw [← F.shiftResponse_zero hd j]
    simp [shiftResponse,shiftJacobian,f]
  rw [hv',norm_neg,hx] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (greenOperator.le_opNorm _) hK).trans_eq (mul_assoc _ _ _).symm)

end EuclideanMidpointRigidity.SmoothEndpointFamily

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
open Set
namespace EuclideanMidpointRigidity.Endpoint

structure ScalarDirichlet (η h : ℝ) (f x v : ℝ → ℝ) : Prop where
  position : ∀ s ∈ Icc (-h) h, HasDerivAt x (v s) s
  velocity : ∀ s ∈ Icc (-h) h, HasDerivAt v (η*v s+f s) s
  left : x (-h)=0
  right : x h=0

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

namespace RealizedChord
variable {Ω : Set (Space d)} {C : Space d → Cubic d} {σ r : ℝ} {p u : Space d} {h : ℝ} {B : Space d →L[ℝ] Space d}
  {F : SmoothEndpointFamily C σ p r} (J : RealizedChord Ω C σ p u h B F)
include J

theorem symmetric_slice (o v : (Space d)) : ⟪o,B v⟫_ℝ =⟪B o,v⟫_ℝ := by
  have ht : 0 ∈ Icc (-h) h := ⟨neg_nonpos.mpr J.positive.le,J.positive.le⟩
  rw [← J.slice 0 ht v,← J.slice 0 ht o,real_inner_smul_right,real_inner_smul_left,K_selfAdjoint]

end RealizedChord
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.RealizedChord
open Endpoint
variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d} {σ r : ℝ} {p u : Space d} {h : ℝ}
  {B : Space d →L[ℝ] Space d} {F : SmoothEndpointFamily C σ p r}
variable (J : RealizedChord Ω C σ p u h B F)
include J

theorem forced_projection (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) {o : (Space d)} {c : ℝ} (ho : B o=c • o)
    (Y : (PhaseCurve d)) (N : (AccelerationCurve d)) (hy : Y=greenOperator (N+F.linearForce (chordEnds p u h) Y))
    (f : ℝ → ℝ) (hf : ∀ t : UnitInterval, ⟪o,N t⟫_ℝ =(chordSpeed h t)^2*f (chordParameter h t)) :
    ∃ X V, ScalarDirichlet (1-2*c) h f X V ∧ X (Real.log (Real.cosh h))=⟪o,midpointEvaluation Y⟫_ℝ := by
  let A := N+F.linearForce (chordEnds p u h) Y
  let x := bvpPosition (0:(Space d)) 0 A
  let v := bvpVelocity (0:(Space d)) 0 A
  have he : Y=affinePhase 0 0+greenOperator A := by
    have hz : affinePhase (0:(Space d)) 0=0 := by ext t : 1; simp [affinePhase]
    rw [hz,zero_add]; exact hy
  have hp (t : UnitInterval) : (x t,v t)=Y t := green_phase_eq he t
  let L : (Space d) →L[ℝ] ℝ := innerSL ℝ o
  have hA (t : UnitInterval) : L (A t)=(chordSpeed h t)^2*f (chordParameter h t)-2*c*chordSpeed h t*L (v t) := by
    change ⟪o,N t+F.linearForce _ Y t⟫_ℝ =_
    rw [inner_add_right,hf,J.force_on_chord hΩ hC,← hp t,real_inner_smul_right,J.symmetric_slice o (v t),ho,real_inner_smul_left]
    change _=_-2*c*chordSpeed h t*⟪o,v t⟫_ℝ
    ring
  have dx (t : ℝ) (_ : t ∈ UnitInterval) : HasDerivAt (L ∘ x) (L (v t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bvpPosition _ _ _ t)
  have dv (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt (L ∘ v)
      ((chordSpeed h t)^2*f (chordParameter h t)-2*c*chordSpeed h t*L (v t)) t := by
    have hv := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_bvpVelocity (0:(Space d)) 0 A t)
    rw [pathExtend_mem A t ht] at hv
    exact hA ⟨t,ht⟩ ▸ hv
  obtain ⟨X,V,hsol,hval⟩ := scalar_response_in_line_coordinate J.positive (v := L ∘ v) dx dv
    (show (L ∘ x) 0=0 by simp [x]) (show (L ∘ x) 1=0 by simp [x])
  exact ⟨X,V,hsol,hval.trans (congrArg (fun z : (Space d) × (Space d) ↦ L z.1) (hp middleParameter))⟩

end EuclideanMidpointRigidity.RealizedChord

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
open Set
namespace EuclideanMidpointRigidity.Endpoint

structure LinePrimitive (η : ℝ) (f : ℝ → ℝ) where
  value : ℝ → ℝ
  slope : ℝ → ℝ
  position : ∀ s, HasDerivAt value (slope s) s
  velocity : ∀ s, HasDerivAt slope (η*slope s+f s) s

def LinePrimitive.add {η : ℝ} {f g : ℝ → ℝ} (P : LinePrimitive η f) (Q : LinePrimitive η g) :
    LinePrimitive η (fun s ↦ f s+g s) where
  value s := P.value s+Q.value s
  slope s := P.slope s+Q.slope s
  position s := (P.position s).fun_add (Q.position s)
  velocity s := by
    apply ((P.velocity s).fun_add (Q.velocity s)).congr_deriv
    ring

def LinePrimitive.scale {η : ℝ} {f : ℝ → ℝ} (P : LinePrimitive η f) (a : ℝ) :
    LinePrimitive η (fun s ↦ a*f s) where
  value s := a*P.value s
  slope s := a*P.slope s
  position s := (P.position s).const_mul a
  velocity s := by
    apply ((P.velocity s).const_mul a).congr_deriv
    ring

theorem exp_line_diff (q s : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (q*t)) (Real.exp (q*s)*q) s := by
  simpa only [mul_one,id_eq] using ((hasDerivAt_id s).const_mul q).exp

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open scoped ContDiff
namespace EuclideanMidpointRigidity.Endpoint

def chordMid (x : ℝ) := Real.log (Real.cosh x)

theorem chordMid_smooth : ContDiff ℝ ∞ chordMid :=
  Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'

theorem chordMid_diff (x : ℝ) : HasDerivAt chordMid (Real.tanh x) x := by
  unfold chordMid
  simpa only [Real.tanh_eq_sinh_div_cosh] using (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace EuclideanMidpointRigidity.Endpoint

def lineIntegral (f : ℝ → ℝ) (x : ℝ) := ∫ t in 0..x, f t

theorem lineIntegral_diff {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (lineIntegral f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem lineIntegral_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lineIntegral f) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x ↦ (lineIntegral_diff hf.continuous x).differentiableAt,?_⟩
  rw [show deriv (lineIntegral f)=f from funext fun x ↦ (lineIntegral_diff hf.continuous x).deriv]
  exact hf

def rateCoordinate (k : ℝ) := lineIntegral fun x ↦ Real.exp (k*x)

theorem rateCoordinate_smooth (k : ℝ) : ContDiff ℝ ∞ (rateCoordinate k) := lineIntegral_smooth (by fun_prop)

theorem rateCoordinate_diff (k x : ℝ) : HasDerivAt (rateCoordinate k) (Real.exp (k*x)) x :=
  lineIntegral_diff (by fun_prop) x

@[simp] theorem rateCoordinate_zero (k : ℝ) : rateCoordinate k 0=0 := by simp [rateCoordinate,lineIntegral]

def ratePrimitive (η : ℝ) (f : ℝ → ℝ) := lineIntegral fun s ↦ Real.exp (η*s)*lineIntegral (fun t ↦ Real.exp ((-η)*t)*f t) s

def rateVelocity (η : ℝ) (f : ℝ → ℝ) (s : ℝ) := Real.exp (η*s)*lineIntegral (fun t ↦ Real.exp ((-η)*t)*f t) s

theorem rateVelocity_smooth (η : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rateVelocity η f) := by
  have he (q : ℝ) : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (q*t)) := by fun_prop
  exact (he η).mul (lineIntegral_smooth ((he (-η)).mul hf))

theorem ratePrimitive_smooth (η : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (ratePrimitive η f) :=
  lineIntegral_smooth (rateVelocity_smooth η hf)

def ratePrimitive_solution (η : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : LinePrimitive η f where
  value := ratePrimitive η f
  slope := rateVelocity η f
  position := lineIntegral_diff (rateVelocity_smooth η hf).continuous
  velocity s := by
    have hd := (exp_line_diff η s).fun_mul (lineIntegral_diff (f := fun t ↦ Real.exp ((-η)*t)*f t) (by fun_prop (disch := exact hf.continuous)) s)
    change HasDerivAt (fun t ↦ Real.exp (η*t)*_) _ s
    apply hd.congr_deriv
    change _ = η * (Real.exp (η*s) * lineIntegral (fun t ↦ Real.exp ((-η)*t)*f t) s) + f s
    rw [neg_mul,Real.exp_neg]
    field_simp [(Real.exp_pos (η*s)).ne'] <;> ring

@[simp] theorem ratePrimitive_zero (η : ℝ) (f : ℝ → ℝ) : ratePrimitive η f 0=0 := by simp [ratePrimitive,lineIntegral]
@[simp] theorem rateVelocity_zero (η : ℝ) (f : ℝ → ℝ) : rateVelocity η f 0=0 := by simp [rateVelocity,lineIntegral]

def universalBoundary (η h : ℝ) (F : ℝ → ℝ) :=
  let A := rateCoordinate η
  let m := chordMid h
  (A h-A (-h))*F m-(A h-A m)*F (-h)-(A m-A (-h))*F h

theorem VanishingResponse.universal_boundary {η h : ℝ} {f : ℝ → ℝ} (H : VanishingResponse η h f)
    (hh : 0< h) (P : LinePrimitive η f) : universalBoundary η h P.value=0 := by
  obtain ⟨X,V,H,hm⟩ := H
  let c := Real.exp ((-η)*(-h))*(V (-h)-P.slope (-h))
  have constancy {g : ℝ → ℝ} (dg : ∀ s ∈ Icc (-h) h, HasDerivAt g 0 s) : ∀ s ∈ Icc (-h) h, g s=g (-h) :=
    constant_of_has_deriv_right_zero (fun x hx ↦ (dg x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (dg x (mem_Icc_of_Ico hx)).hasDerivWithinAt)
  have hc : ∀ s ∈ Icc (-h) h, Real.exp ((-η)*s)*(V s-P.slope s)=c := by
    apply constancy (g := fun s ↦ Real.exp ((-η)*s)*(V s-P.slope s))
    intro s hs
    apply ((exp_line_diff (-η) s).fun_mul ((H.velocity s hs).fun_sub (P.velocity s))).congr_deriv
    ring
  have hv (s : ℝ) (hs : s ∈ Icc (-h) h) : V s-P.slope s=c*Real.exp (η*s) := by
    rw [← hc s hs,neg_mul,Real.exp_neg]
    field_simp [(Real.exp_pos (η*s)).ne']
  let a := X (-h)-P.value (-h)-c*rateCoordinate η (-h)
  have ha : ∀ s ∈ Icc (-h) h, X s-P.value s-c*rateCoordinate η s=a := by
    apply constancy (g := fun s ↦ X s-P.value s-c*rateCoordinate η s)
    intro s hs
    apply (((H.position s hs).fun_sub (P.position s)).fun_sub ((rateCoordinate_diff η s).const_mul c)).congr_deriv
    rw [hv s hs]; ring
  have hmem := chordParameter_bounds hh.le (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
  rw [chordParameter_half] at hmem
  have hl := ha (-h) (left_mem_Icc.mpr (by linarith))
  have hr := ha h (right_mem_Icc.mpr (by linarith))
  have hm' := ha _ hmem
  rw [hm] at hm'
  rw [H.left] at hl
  rw [H.right] at hr
  dsimp only [universalBoundary,chordMid]
  linear_combination -(rateCoordinate η h-rateCoordinate η (-h))*hm'+
    (rateCoordinate η h-rateCoordinate η (Real.log (Real.cosh h)))*hl+
    (rateCoordinate η (Real.log (Real.cosh h))-rateCoordinate η (-h))*hr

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

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

structure RationalJet where
  value : ℝ → ℝ
  coeff : ℕ → ℚ
  smooth : ContDiff ℝ ∞ value
  correct : ∀ n, iteratedDeriv n value 0=(coeff n:ℝ)

namespace RationalJet

theorem iterated_zero_of_right {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ᶠ x in 𝓝[>] (0:ℝ), f x=0) (n : ℕ) : iteratedDeriv n f 0=0 := by
  obtain ⟨ε,hε,hx⟩ := (mem_nhdsGT_iff_exists_Ioc_subset.mp hz)
  have near : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 ε :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε))
  have hd : ∀ᶠ x in 𝓝[>] (0:ℝ), iteratedDeriv n f x=0 := by
    filter_upwards [near] with x hxi
    have he : f =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxi)
      fun y hy ↦ hx ⟨hy.1,hy.2.le⟩
    rw [he.iteratedDeriv_eq (n := n)]
    simp [iteratedDeriv_const]
  have hc : Continuous (iteratedDeriv n f) :=
    (contDiffOn_univ.mp (smooth_line_derivative isOpen_univ hf.contDiffOn n)).continuous
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hd.mono fun _ he ↦ he.symm))

end RationalJet
end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Endpoint

def atMidCoeff (a : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0,k,j => if k=0 then a j else 0
  | n+1,k,j => k*atMidCoeff a n (k-1) j-k*atMidCoeff a n (k+1) j+atMidCoeff a n (k+1) (j+1)

private def composedTerm (f : ℝ → ℝ) (k j : ℕ) (x : ℝ) :=
  (Real.tanh x)^k*iteratedDeriv j f (chordMid x)

private theorem allDerivSmooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j f) :=
  contDiffOn_univ.mp (smooth_line_derivative isOpen_univ hf.contDiffOn j)

private theorem tanhSmooth : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh=fun x ↦ Real.sinh x/Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private theorem termSmooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) : ContDiff ℝ ∞ (composedTerm f k j) :=
  (tanhSmooth.pow k).mul ((allDerivSmooth hf j).comp chordMid_smooth)

private theorem termDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k j : ℕ) :
    deriv (composedTerm f k j)=fun x ↦ (k:ℝ)*composedTerm f (k-1) j x-
      (k:ℝ)*composedTerm f (k+1) j x+composedTerm f (k+1) (j+1) x := by
  funext x
  have ht : HasDerivAt Real.tanh (1-(Real.tanh x)^2) x := by
    have h := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    rw [show Real.tanh=fun u ↦ Real.sinh u/Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
    apply h.congr_deriv
    field_simp [(Real.cosh_pos x).ne'] <;> ring
  have hd := (hasDerivAt_line_derivative isOpen_univ hf.contDiffOn (mem_univ (chordMid x)) j).comp x (chordMid_diff x)
  have h := ((ht.fun_pow k).fun_mul hd).deriv
  change deriv (fun t ↦ (Real.tanh t)^k*((iteratedDeriv j f) ∘ chordMid) t) x=_
  rw [h]
  cases k <;> simp only [composedTerm,Function.comp_apply,Nat.cast_zero,Nat.cast_add,Nat.cast_one,
    Nat.add_one_sub_one,pow_zero,pow_succ,zero_mul,one_mul,sub_self,zero_add] <;> ring

theorem atMidCoeff_correct {f : ℝ → ℝ} {a : ℕ → ℝ} (hf : ContDiff ℝ ∞ f) (ha : ∀ j, iteratedDeriv j f 0=a j)
    (n : ℕ) : iteratedDeriv n (fun x ↦ f (chordMid x)) 0=atMidCoeff a n 0 0 := by
  have calc' (m k j : ℕ) : iteratedDeriv m (composedTerm f k j) 0=atMidCoeff a m k j := by
    induction m generalizing k j with
    | zero => cases k <;> simp [composedTerm,chordMid,atMidCoeff,ha]
    | succ m ih =>
      rw [iteratedDeriv_succ',termDiff hf]
      have h₁ := (contDiff_const (c := (k:ℝ))).mul (termSmooth hf (k-1) j)
      have h₂ := (contDiff_const (c := (k:ℝ))).mul (termSmooth hf (k+1) j)
      rw [iteratedDeriv_fun_add ((h₁.sub h₂).contDiffAt.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)) ((termSmooth hf (k+1) (j+1)).contDiffAt.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)),
        iteratedDeriv_fun_sub (h₁.contDiffAt.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)) (h₂.contDiffAt.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)),
        iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
      simp only [ih,atMidCoeff]
  rw [← show composedTerm f 0 0=fun x ↦ f (chordMid x) by funext x; simp [composedTerm]]
  exact calc' n 0 0

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.Endpoint

def coordinateCoeff (k : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => k^n

def solutionCoeff (η : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => η*solutionCoeff η a (n+1)+a n

def oneCoeff (n : ℕ) : ℝ := if n=0 then 1 else 0

theorem coordinateCoeff_correct (k : ℝ) (n : ℕ) : iteratedDeriv n (rateCoordinate k) 0=coordinateCoeff k n := by
  cases n with
  | zero => simp [coordinateCoeff]
  | succ n =>
    rw [iteratedDeriv_succ',show deriv (rateCoordinate k)=fun t ↦ Real.exp (k*t) from funext fun x ↦ (rateCoordinate_diff k x).deriv]
    simp [iteratedDeriv_exp_const_mul,coordinateCoeff]

theorem solutionCoeff_correct {f : ℝ → ℝ} {a : ℕ → ℝ} (η : ℝ) (hf : ContDiff ℝ ∞ f)
    (ha : ∀ n, iteratedDeriv n f 0=a n) (n : ℕ) :
    iteratedDeriv n (ratePrimitive η f) 0=solutionCoeff η a n := by
  have dx : deriv (ratePrimitive η f)=rateVelocity η f := funext fun s ↦ ((ratePrimitive_solution η hf).position s).deriv
  have dv : deriv (rateVelocity η f)=fun s ↦ η*rateVelocity η f s+f s := funext fun s ↦ ((ratePrimitive_solution η hf).velocity s).deriv
  induction n with
  | zero => simp [solutionCoeff]
  | succ n ih =>
    cases n with
    | zero => change iteratedDeriv 1 (ratePrimitive η f) 0=0; rw [iteratedDeriv_one,dx,rateVelocity_zero]
    | succ n =>
      rw [iteratedDeriv_succ',dx,iteratedDeriv_succ',dv,iteratedDeriv_fun_add
        ((contDiff_const.mul (rateVelocity_smooth η hf)).contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) (hf.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)),iteratedDeriv_const_mul_field]
      rw [iteratedDeriv_succ',dx] at ih
      rw [ih,ha,solutionCoeff]

structure RealJet where
  value : ℝ → ℝ
  coeff : ℕ → ℝ
  smooth : ContDiff ℝ ∞ value
  correct : ∀ n, iteratedDeriv n value 0=coeff n

namespace RealJet

def coord (k : ℝ) : RealJet := ⟨rateCoordinate k,coordinateCoeff k,rateCoordinate_smooth k,coordinateCoeff_correct k⟩
def forced (η : ℝ) (F : RealJet) : RealJet := ⟨ratePrimitive η F.value,solutionCoeff η F.coeff,
  ratePrimitive_smooth η F.smooth,solutionCoeff_correct η F.smooth F.correct⟩
def one : RealJet := ⟨fun _ ↦ 1,oneCoeff,contDiff_const,fun n ↦ by cases n <;> simp [oneCoeff,iteratedDeriv_const]⟩

def sub (F G : RealJet) : RealJet := ⟨fun x ↦ F.value x-G.value x,fun n ↦ F.coeff n-G.coeff n,
  F.smooth.sub G.smooth,fun n ↦ by rw [iteratedDeriv_fun_sub (F.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) (G.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)),F.correct,G.correct]⟩

def halfSum (F G : RealJet) : RealJet := ⟨fun x ↦ (F.value x+G.value x)/2,fun n ↦ (F.coeff n+G.coeff n)/2,
  (F.smooth.add G.smooth).div_const _,fun n ↦ by rw [iteratedDeriv_div_const,iteratedDeriv_fun_add
    (F.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) (G.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)),F.correct,G.correct]⟩

def productCoeff (a b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*a i*b (n-i)

def mul (F G : RealJet) : RealJet := ⟨fun x ↦ F.value x*G.value x,productCoeff F.coeff G.coeff,F.smooth.mul G.smooth,fun n ↦ by
  rw [iteratedDeriv_fun_mul (F.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n)) (G.smooth.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl n))]
  simp only [productCoeff,F.correct,G.correct]⟩

def atMinus (F : RealJet) : RealJet := ⟨fun x ↦ F.value (-x),fun n ↦ (-1)^n*F.coeff n,F.smooth.comp contDiff_id.neg,fun n ↦ by simp [iteratedDeriv_comp_neg,F.correct]⟩

def atMid (F : RealJet) : RealJet := ⟨fun x ↦ F.value (chordMid x),fun n ↦ atMidCoeff F.coeff n 0 0,
  F.smooth.comp chordMid_smooth,atMidCoeff_correct F.smooth F.correct⟩

def boundary (η : ℝ) (F : RealJet) : RealJet :=
  let A := coord η
  ((((A.sub A.atMinus).mul F.atMid).sub ((A.sub A.atMid).mul F.atMinus))).sub ((A.atMid.sub A.atMinus).mul F)

end RealJet

def centeredCoordinate (k h s : ℝ) := rateCoordinate k s-(rateCoordinate k h+rateCoordinate k (-h))/2

def firstTiltJet (η k : ℝ) : RealJet :=
  let Q := RealJet.coord k
  (RealJet.boundary η (RealJet.forced η Q)).sub
    ((Q.halfSum Q.atMinus).mul (RealJet.boundary η (RealJet.forced η RealJet.one)))

theorem firstTiltJet_law (η k : ℝ) (hv : ∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (centeredCoordinate k h))
    (n : ℕ) : (firstTiltJet η k).coeff n=0 := by
  rw [← (firstTiltJet η k).correct]
  apply RationalJet.iterated_zero_of_right (firstTiltJet η k).smooth
  filter_upwards [hv,self_mem_nhdsWithin] with h hh hp
  let c := (rateCoordinate k h+rateCoordinate k (-h))/2
  let F := ratePrimitive_solution η (rateCoordinate_smooth k)
  let G := ratePrimitive_solution η (contDiff_const (c := (1:ℝ)))
  have hb := (hh.congr (g := fun s ↦ rateCoordinate k s+(-c)*1) (fun s _ ↦ by dsimp [centeredCoordinate,c]; ring)).universal_boundary hp (F.add (G.scale (-c)))
  change universalBoundary η h (fun s ↦ F.value s+(-c)*G.value s)=0 at hb
  change universalBoundary η h F.value-c*universalBoundary η h G.value=0
  dsimp [universalBoundary] at hb ⊢
  linear_combination hb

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
open Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

def Endpoint.ChordProfile.ends {κ : ℝ} (P : ChordProfile κ) (h : ℝ) (v : (Space d)) : ((Space d) × (Space d)) := (P.value (-h) • v,P.value h • v)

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

def chordWeight (h : ℝ) (hh : 0< h) : C(UnitInterval,ℝ) :=
  ⟨fun t ↦ (chordSpeed h t)^2,(continuousOn_iff_continuous_domRestrict.mp
    (HasDerivAt.continuousOn fun t ht ↦ hasDerivAt_chordSpeed hh.le ht)).pow 2⟩

def weightedPosition (h : ℝ) (hh : 0< h) : (PhaseCurve d) →L[ℝ] ((Space d) →L[ℝ] (Space d)) →L[ℝ] (AccelerationCurve d) := by
  let w := chordWeight h hh
  let a := fun (Y : (PhaseCurve d)) (M : ((Space d) →L[ℝ] (Space d))) ↦ (⟨fun t ↦ w t • M (Y t).1,
    w.continuous.smul (M.continuous.comp (continuous_fst.comp Y.continuous))⟩ : (AccelerationCurve d))
  let L := LinearMap.mk₂ ℝ a
    (by intro X Y M; ext t : 1; simp [a,map_add,smul_add])
    (by intro r X M; ext t : 1; simp [a,smul_comm r])
    (by intro X L M; ext t : 1; simp [a,smul_add])
    (by intro r X M; ext t : 1; simp [a,smul_comm r])
  refine LinearMap.mkContinuous₂ («E» := (PhaseCurve d)) (F := ((Space d) →L[ℝ] (Space d))) (G := (AccelerationCurve d)) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) L ‖w‖ ?_
  intro Y M
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖w t • M (Y t).1‖≤_
  rw [norm_smul]
  have hY : ‖(Y t).1‖≤‖Y‖ := (norm_fst_le (Y t)).trans (Y.norm_coe_le_norm t)
  calc
    _ ≤ ‖w‖*(‖M‖*‖Y‖) := mul_le_mul (w.norm_coe_le_norm t)
      ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

theorem weightedPosition_apply (h : ℝ) (hh : 0< h) (Y : (PhaseCurve d)) (M : ((Space d) →L[ℝ] (Space d))) (t : UnitInterval) :
    weightedPosition h hh Y M t=(chordSpeed h t)^2 • M (Y t).1 := rfl

def Endpoint.centeredProfile (k h : ℝ) : ChordProfile k where
  value := centeredCoordinate k h
  slope s := Real.exp (k*s)
  first s := (rateCoordinate_diff k s).sub_const _
  second s := by simpa only [mul_comm k] using exp_line_diff k s

theorem Endpoint.centered_ends (k h : ℝ) (w : (Space d)) :
    ((centeredProfile k h).ends h w).swap= -((centeredProfile k h).ends h w) := by
  apply Prod.ext <;> dsimp [ChordProfile.ends,centeredProfile,centeredCoordinate] <;> module

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

def spatialSlice (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) →L[ℝ] (Space d) :=
  ((ContinuousLinearMap.apply ℝ (Space d) h).comp ((ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) h).comp (cubicSubspace d).subtypeL)).comp J

end EuclideanMidpointRigidity.Horizontal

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
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)
include H

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Polynomial
open scoped Topology Polynomial
namespace EuclideanMidpointRigidity

def PolynomialGerm (f : ℝ → ℝ) : Prop := ∃ P : ℝ[X], f =ᶠ[𝓝 0] P.eval

namespace PolynomialGerm

theorem congr {f g : ℝ → ℝ} (hf : PolynomialGerm f) (he : g =ᶠ[𝓝 0] f) : PolynomialGerm g := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P,he.trans hP⟩

theorem quadratic (a b c : ℝ) : PolynomialGerm (fun t ↦ a+t*b+t^2*c) := by
  refine ⟨C a+X*C b+X^2*C c,Eventually.of_forall fun t ↦ ?_⟩
  simp; ring

theorem sub {f g : ℝ → ℝ} (hf : PolynomialGerm f) (hg : PolynomialGerm g) : PolynomialGerm (fun t ↦ f t-g t) := by
  obtain ⟨P,hP⟩ := hf; obtain ⟨Q,hQ⟩ := hg
  refine ⟨P-Q,?_⟩
  filter_upwards [hP,hQ] with t hp hq
  simp [hp,hq]

theorem add {f g : ℝ → ℝ} (hf : PolynomialGerm f) (hg : PolynomialGerm g) : PolynomialGerm (fun t ↦ f t+g t) := by
  obtain ⟨P,hP⟩ := hf; obtain ⟨Q,hQ⟩ := hg
  refine ⟨P+Q,?_⟩
  filter_upwards [hP,hQ] with t hp hq
  simp [hp,hq]

theorem scale {f : ℝ → ℝ} (hf : PolynomialGerm f) (c : ℝ) : PolynomialGerm (fun t ↦ c*f t) := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨C c*P,hP.mono fun t ht ↦ ?_⟩
  simp [ht]

theorem eval_constant_of_bounded (P : ℝ[X]) (M : ℝ) (hb : ∀ t, |P.eval t|≤ M) (t : ℝ) : P.eval t=P.eval 0 := by
  have h : P.natDegree≤0 := by
    by_contra! h
    have hd := natDegree_pos_iff_degree_pos.mp h
    rcases le_total 0 P.leadingCoeff with hp|hn
    · obtain ⟨x,hx⟩ := ((P.tendsto_atTop_of_leadingCoeff_nonneg hd hp).eventually_gt_atTop M).exists
      exact (not_lt_of_ge ((le_abs_self _).trans (hb x))) hx
    · obtain ⟨x,hx⟩ := ((P.tendsto_atBot_of_leadingCoeff_nonpos hd hn).eventually_lt_atBot (-M)).exists
      linarith [neg_le_abs (P.eval x),hb x]
  rw [eq_C_of_natDegree_le_zero h,eval_C,eval_C]

theorem constant_of_square_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hf : ∀ i, PolynomialGerm (f i))
    (c : ℝ) (hc : ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, (f i t)^2=c) (i : ι) :
    f i =ᶠ[𝓝 0] (fun _ ↦ f i 0) := by
  classical
  choose P hP using hf
  let Q := ∑ j, (P j)^2
  have he (t : ℝ) : Q.eval t=∑ j, ((P j).eval t)^2 := by simp [Q,Polynomial.eval_finsetSum]
  have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, f j t=(P j).eval t := eventually_all.mpr hP
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), Q.eval t=(C c).eval t := by
    filter_upwards [hc,hp] with t ht h
    simpa only [he,eval_C,← h] using ht
  have hQ := Q.eq_of_infinite_eval_eq (C c) (infinite_of_mem_nhds 0 hn)
  have hsum (t : ℝ) : ∑ j, ((P j).eval t)^2=c := by rw [← he,hQ,eval_C]
  have hbound (t : ℝ) : |(P i).eval t|≤|c|+1 := by
    have hh : ((P i).eval t)^2≤ c := (Finset.single_le_sum (fun j _ ↦ sq_nonneg ((P j).eval t)) (Finset.mem_univ i)).trans_eq (hsum t)
    have hc' := le_abs_self c
    by_cases h : 0≤(P i).eval t
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg ((P i).eval t-1/2)]
    · rw [abs_of_neg (lt_of_not_ge h)]; nlinarith [sq_nonneg ((P i).eval t+1/2)]
  exact (hP i).mono fun t ht ↦ ht.trans ((eval_constant_of_bounded (P i) _ hbound t).trans (hP i).eq_of_nhds.symm)

end PolynomialGerm
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
variable {d : ℕ}

def squareValue (B : ((Space d) →L[ℝ] (Space d))) (w : (Space d)) := ⟪B w,w⟫_ℝ

theorem killing_chord {W : Set (Space d)} {B : (Space d) → ((Space d) →L[ℝ] (Space d))} (hW : IsOpen W) (hv : Convex ℝ W) (hB : DifferentiableOn ℝ B W)
    (hK : ∀ x ∈ W, ∀ w, squareValue (fderiv ℝ B x w) w=0) {x y : (Space d)} (hx : x ∈ W) (hy : y ∈ W) :
    squareValue (B y) (y-x)=squareValue (B x) (y-x) := by
  let w := y-x
  let L := fun t : ℝ ↦ x+t • w
  let f := fun t : ℝ ↦ squareValue (B (L t)) w
  have hL (t : ℝ) : HasDerivAt L w t := by
    simpa only [L,zero_add,one_smul,id_eq] using (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const w)
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : L t ∈ W := by
    have h := hv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    dsimp only [L,w]
    module
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    have h := ((hB.differentiableAt (hW.mem_nhds (hm t ht))).hasFDerivAt.comp_hasDerivAt t (hL t)).clm_apply (hasDerivAt_const t w)
    have h' := h.inner ℝ (hasDerivAt_const t w)
    have hz : ⟪(fderiv ℝ B (L t) w) w,w⟫_ℝ =0 := hK _ (hm t ht) w
    simpa only [f,squareValue,Function.comp_apply,map_zero,add_zero,zero_add,inner_zero_right,hz] using h'
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f (by norm_num : (0:ℝ)<1)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s ⟨hs.1.le,hs.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hd t ⟨ht.1.le,ht.2.le⟩).deriv,sub_zero,div_one] at he
  have hh : f 1=f 0 := sub_eq_zero.mp he.symm
  simpa only [f,L,w,one_smul,zero_smul,add_zero,add_sub_cancel] using hh

private theorem quadratic_line (A : ((Space d) →L[ℝ] (Space d))) (b v : (Space d)) :
    PolynomialGerm (fun t : ℝ ↦ squareValue A (b+t • v)) := by
  apply (PolynomialGerm.quadratic (squareValue A b) (⟪A b,v⟫_ℝ +⟪A v,b⟫_ℝ) (squareValue A v)).congr
  apply Eventually.of_forall; intro t
  simp only [squareValue,map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  ring

theorem polynomial_direction {W : Set (Space d)} {B : (Space d) → ((Space d) →L[ℝ] (Space d))} (hW : IsOpen W)
    (hc : ∀ x ∈ W, ∀ y ∈ W, squareValue (B y) (y-x)=squareValue (B x) (y-x))
    {p : (Space d)} (hp : p ∈ W) (v w : (Space d)) : PolynomialGerm (fun t : ℝ ↦ squareValue (B (p+t • v)) w) := by
  have hnear (b : (Space d)) : ∀ᶠ t in 𝓝 (0:ℝ), p+t • b ∈ W := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    (hW.mem_nhds (by simpa using hp : p+(0:ℝ) • b ∈ W))
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), p-t • w ∈ W := by
    simpa only [smul_neg,← sub_eq_add_neg] using hnear (-w)
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0< t := self_mem_nhdsWithin
  obtain ⟨s,hs,ha,hb⟩ := (hpos.and (((hnear w).and hm).filter_mono nhdsWithin_le_nhds)).exists
  let Q := fun (x : (Space d)) (t : ℝ) ↦ squareValue (B x) ((p-x)+t • v)
  have hQ (x : (Space d)) : PolynomialGerm (Q x) := quadratic_line _ _ _
  let a := p+s • w
  let b := p-s • w
  apply ((((hQ a).add (hQ b)).sub ((hQ p).scale 2)).scale (2*s^2)⁻¹).congr
  filter_upwards [hnear v] with t ht
  let y := p+t • v
  have h (x : (Space d)) (hx : x ∈ W) : Q x t=squareValue (B y) (y-x) := by
    have e : p-x+t • v=y-x := by dsimp only [y]; abel
    exact (congrArg (squareValue (B x)) e).trans (hc x hx y ht).symm
  have hya : y-a=t • v-s • w := by dsimp only [y,a]; abel
  have hyb : y-b=t • v+s • w := by dsimp only [y,b]; abel
  have hyp : y-p=t • v := by dsimp only [y]; abel
  change squareValue (B y) w=(2*s^2)⁻¹*((Q a t+Q b t)-2*Q p t)
  rw [h a ha,h b hb,h p hp,hya,hyb,hyp]
  simp only [squareValue,map_sub,map_add,map_smul,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  field_simp [hs.ne']
  ring

theorem polynomial_entry {W : Set (Space d)} {B : (Space d) → ((Space d) →L[ℝ] (Space d))} (hW : IsOpen W)
    (hc : ∀ x ∈ W, ∀ y ∈ W, squareValue (B y) (y-x)=squareValue (B x) (y-x))
    (hB : ∀ x ∈ W, ∀ v w, ⟪B x v,w⟫_ℝ =⟪v,B x w⟫_ℝ) {p : (Space d)} (hp : p ∈ W) (v a b : (Space d)) :
    PolynomialGerm (fun t : ℝ ↦ ⟪B (p+t • v) a,b⟫_ℝ) := by
  have H := polynomial_direction hW hc hp v
  apply ((((H (a+b)).sub (H a)).sub (H b)).scale (1/2)).congr
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), p+t • v ∈ W := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    (hW.mem_nhds (by simpa using hp : p+(0:ℝ) • v ∈ W))
  filter_upwards [ht] with t ht
  simp only [squareValue,map_add,inner_add_left,inner_add_right,hB _ ht b a,real_inner_comm b (B (p+t • v) a)]
  ring

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def entry (J : (Space d) →L[ℝ] (Cubic d)) (u l x y : (Space d)) := ⟪K (J l) u x,y⟫_ℝ

theorem entry_swap (J : (Space d) →L[ℝ] (Cubic d)) (u l x y : (Space d)) : entry J u l x y=entry J u l y x :=
  jetEntry_swap₂ J l u x y

theorem inner_slot (c : (Cubic d)) (x y z : (Space d)) : ⟪K c x y,z⟫_ℝ =⟪K c z x,y⟫_ℝ :=
  (cubicEntry_swap₂ c x y z).trans (cubicEntry_swap₁ c x z y)

theorem scalar_rows {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u)
    (hJ : ∀ l, K (J l) u u=0) (hU : J u=0) (v : (Space d)) :
    let B := K c u
    let A := entry J u
    2*A v v v-4*A v v (B v)+10*A (B v) v v=0 ∧
      -4*A v v v-4*A v v (B v)+20*A (B v) v v=0 := by
  let B := K c u
  let A := entry J u
  have hK (x y : (Space d)) : K (0:(Cubic d)) x y=0 := rfl
  have hR (l x y : (Space d)) : ⟪K (J l) x y,u⟫_ℝ =A l x y := inner_slot _ _ _ _
  have hA (l x : (Space d)) : A l u x=0 := by simp only [A,entry,hJ,inner_zero_left]
  have hv (w : (Space d)) : ⟪K c v w,u⟫_ℝ =⟪w,B v⟫_ℝ := by rw [K_selfAdjoint,K_symm c v u]
  have he (w : (Space d)) : ⟪K c u w,u⟫_ℝ =⟪w,u⟫_ℝ := by rw [K_selfAdjoint,hu]
  have hw (w : (Space d)) : ⟪K c u w,v⟫_ℝ =⟪w,B v⟫_ℝ := K_selfAdjoint _ _ _ _
  have htor (l x : (Space d)) : ⟪K (J l) u x,B v⟫_ℝ =A l x (B v) := rfl
  have htv (l x : (Space d)) : ⟪K (J l) u x,v⟫_ℝ =A l x v := rfl
  have h₀ (w : (Space d)) : K c w 0=0 := map_zero _
  have ha := row31_zero hE u v u
  have hb := row22_zero hE v u v
  simp only [row31,row22,term,K_symm c v u,hu,hU,hK,hJ,h₀,hv,he,hw,hR,htor,htv,hA,
    K_symm (J v) v u,inner_zero_left,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at ha hb
  change 2*A v v v-4*A v v (B v)+10*A (B v) v v=0 ∧ -4*A v v v-4*A v v (B v)+20*A (B v) v v=0
  dsimp only [A,B,entry] at ha hb ⊢
  have hz (l : (Space d)) : ⟪K (J l) u v,u⟫_ℝ =0 := by rw [K_selfAdjoint,hJ,inner_zero_right]
  have hswap : ⟪K (J v) u (K c u v),v⟫_ℝ =⟪K (J v) u v,K c u v⟫_ℝ := jetEntry_swap₂ J v u _ _
  simp only [hz,K_symm (J (K c u v)) v u,hswap,mul_zero] at ha hb
  constructor <;> linarith only [ha,hb]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
abbrev RealTrilinear (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ

namespace RealTrilinear

def six (A : RealTrilinear E) (x y z : E) :=
  A x y z+A x z y+A y x z+A y z x+A z x y+A z y x

def symmetrize (A : RealTrilinear E) : RealTrilinear E where
  toFun x := LinearMap.mk₂ ℝ (six A x)
    (by intros; simp only [six,map_add,LinearMap.add_apply,add_apply]; ring)
    (by intros; simp only [six,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul]; ring)
    (by intros; simp only [six,map_add,LinearMap.add_apply,add_apply]; ring)
    (by intros; simp only [six,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul]; ring)
  map_add' x y := by ext v w; simp only [LinearMap.mk₂_apply,six,map_add,LinearMap.add_apply,add_apply]; ring
  map_smul' r x := by ext v w; simp only [LinearMap.mk₂_apply,six,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul,RingHom.id_apply]; ring

private def defect (A : RealTrilinear E) (B : E →ₗ[ℝ] E) (v : E) :=
  5*(A (B v) v v+A v (B v) v+A v v (B v))-23*A v v v

set_option maxHeartbeats 1600000 in
theorem six_zero {A : RealTrilinear E} {B : E →ₗ[ℝ] E}
    (h : ∀ v, 5*(A (B v) v v+A v (B v) v+A v v (B v))=23*A v v v)
    {x y z : E} {a b c : ℝ} (hx : B x=a • x) (hy : B y=b • y) (hz : B z=c • z)
    (hbound : a+b+c≤3) : six A x y z=0 := by
  let f := defect A B
  have hzero (v : E) : f v=0 := sub_eq_zero.mpr (h v)
  have hpolar : (5*(a+b+c)-23)*six A x y z=
      f (x+y+z)-f (x+y)-f (x+z)-f (y+z)+f x+f y+f z := by
    simp only [f,defect,six,map_add,LinearMap.add_apply,add_apply,hx,hy,hz,map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul]
    ring
  simp only [hzero,sub_self,add_zero] at hpolar
  exact (mul_eq_zero.mp hpolar).resolve_left (by linarith)

theorem diagonal_zero {ι : Type*} (B : Module.Basis ι ℝ E) (L : E →ₗ[ℝ] E) (b : ι → ℝ)
    (he : ∀ i, L (B i)=b i • B i) (hb : ∀ i, b i≤1) (A : RealTrilinear E)
    (h : ∀ v, 5*(A (L v) v v+A v (L v) v+A v v (L v))=23*A v v v) (v : E) : A v v v=0 := by
  have hz : symmetrize A=0 := by
    apply B.ext; intro i
    apply B.ext; intro j
    apply B.ext; intro k
    change six A (B i) (B j) (B k)=0
    exact six_zero h (he i) (he j) (he k) (by linarith [hb i,hb j,hb k])
  have hh : six A v v v=0 := DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hz v) v) v
  dsimp only [six] at hh
  linarith

end RealTrilinear
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def entryForm (J : (Space d) →L[ℝ] (Cubic d)) (u : (Space d)) : RealTrilinear (Space d) where
  toFun l := LinearMap.mk₂ ℝ (entry J u l)
    (by intros; simp [entry,K_add_right,inner_add_left])
    (by intros; simp [entry,K_smul_right,real_inner_smul_left])
    (by intros; simp [entry,inner_add_right])
    (by intros; simp [entry,real_inner_smul_right])
  map_add' x y := by
    ext v w
    change entry J u (x+y) v w = entry J u x v w + entry J u y v w
    simp only [entry,map_add,K_add_coeff,inner_add_left]
  map_smul' r x := by
    ext v w
    change entry J u (r • x) v w = r * entry J u x v w
    simp only [entry,map_smul,K_smul_coeff,real_inner_smul_left]

structure SliceFrame (c : (Cubic d)) (u : (Space d)) where
  n : ℕ
  basis : OrthonormalBasis (Unit ⊕ Fin n) ℝ (Space d)
  eigenvalue : Unit ⊕ Fin n → ℝ
  eigen : ∀ i, K c u (basis i)=eigenvalue i • basis i
  bound : ∀ i, eigenvalue i≤1

theorem diagonal_identities {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (F : SliceFrame c u)
    (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u) (hJ : ∀ l, K (J l) u u=0) (hU : J u=0) (v : (Space d)) :
    entry J u v v v=0 ∧ entry J u (K c u v) v v=0 := by
  let B := (c.val u).toLinearMap
  let A := entryForm J u
  have h (w : (Space d)) : 5*(A (B w) w w+A w (B w) w+A w w (B w))=23*A w w w := by
    change 5*(entry J u (K c u w) w w+entry J u w (K c u w) w+entry J u w w (K c u w))=23*entry J u w w w
    rw [entry_swap J u w (K c u w) w]
    obtain ⟨h₁,h₂⟩ := scalar_rows hE hu hJ hU w
    linarith only [h₁,h₂]
  have hp : entry J u v v v=0 := RealTrilinear.diagonal_zero F.basis.toBasis B F.eigenvalue F.eigen F.bound A h v
  obtain ⟨h₁,h₂⟩ := scalar_rows hE hu hJ hU v
  exact ⟨hp,by linarith only [h₁,h₂,hp]⟩

private theorem repeated_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u x y : (Space d)} {b s : ℝ}
    (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u) (hJ : ∀ l, K (J l) u u=0) (hU : J u=0)
    (hx : K c u x=b • x) (hy : K c u y=s • y) :
    (4*s+12*b-4)*entry J u x x y=0 := by
  have h := row22_zero hE y u x
  have hK (v w : (Space d)) : K (0:(Cubic d)) v w=0 := rfl
  have h₀ (w : (Space d)) : K c w 0=0 := map_zero _
  have he (w : (Space d)) : ⟪K c u w,y⟫_ℝ =s*⟪w,y⟫_ℝ := by rw [K_selfAdjoint,hy,real_inner_smul_right]
  simp only [row22,term,K_symm c x u,hu,hJ,hU,hK,h₀,he,hx,map_smul,K_smul_coeff,K_smul_right,K_symm (J x) x u,
    inner_zero_left,real_inner_smul_left,mul_zero,add_zero,zero_add,sub_zero] at h
  dsimp only [entry]
  linarith only [h]

theorem weighted_diagonal {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (F : SliceFrame c u)
    (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u) (hJ : ∀ l, K (J l) u u=0) (hU : J u=0)
    {x y : (Space d)} {b s : ℝ} (hx : K c u x=b • x) (hy : K c u y=s • y) :
    (1/2-2*b)*entry J u y x x=0 := by
  let A := entryForm J u
  let B := (c.val u).toLinearMap
  have h₁ (v : (Space d)) : A v v v=0 := (diagonal_identities F hE hu hJ hU v).1
  have h₂ (v : (Space d)) : A (B v) v v=0 := (diagonal_identities F hE hu hJ hU v).2
  have he₁ : B x=b • x := hx
  have he₂ : B y=s • y := hy
  have hswap : A x y x=A x x y := entry_swap J u x y x
  have ht : 2*A x x y+A y x x=0 := by
    have hp := h₁ (x+y)
    have hm := h₁ (x-y)
    simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,h₁,hswap] at hp hm
    linarith only [hp,hm]
  have hs : 2*b*A x x y+s*A y x x=0 := by
    have hp := h₂ (x+y)
    have hm := h₂ (x-y)
    simp only [map_add,map_sub,he₁,he₂,map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,h₁,hswap] at hp hm
    linarith only [hp,hm]
  have hdiff : (s-b)*A y x x=0 := by linear_combination hs-b*ht
  by_cases he : s=b
  · subst s
    have hr : (4*b+12*b-4)*A x x y=0 := repeated_row hE hu hJ hU hx hy
    change (1/2-2*b)*A y x x=0
    linear_combination (1/2-2*b)*ht+hr/4
  · change (1/2-2*b)*A y x x=0
    rw [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr he),mul_zero]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped ContDiff InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def sliceMap (u : (Space d)) : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d)) := (ContinuousLinearMap.apply ℝ ((Space d) →L[ℝ] (Space d)) u).comp (cubicSubspace d).subtypeL

theorem trace_rate_zero {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (F : SliceFrame c u)
    (hE : ∀ v, obstruction c J v=0) (hu : K c u u=u) (hJ : ∀ l, K (J l) u u=0) (hU : J u=0) (v : (Space d)) :
    operatorTrace (weightDerivative (sliceMap u c) (sliceMap u (J v)))=0 := by
  rw [operatorTrace_in_basis F.basis]
  apply Finset.sum_eq_zero
  intro i _
  have he : ∀ j, sliceMap u c (F.basis j)=F.eigenvalue j • F.basis j := F.eigen
  have hs : ∀ x y, ⟪x,sliceMap u c y⟫_ℝ =⟪sliceMap u c x,y⟫_ℝ := fun x y ↦ (K_selfAdjoint c u x y).symm
  rw [operatorEntry_weight_rate F.basis (sliceMap u c) (sliceMap u (J v)) F.eigenvalue hs he]
  let x := F.basis i
  let b := F.eigenvalue i
  change (1/2-b-b)*⟪x,K (J v) u x⟫_ℝ =0
  let M := ((1/2-2*b) : ℝ) • ((innerSL ℝ x).comp (((ContinuousLinearMap.apply ℝ (Space d) x).comp (sliceMap u)).comp J))
  have hm (j) : M (F.basis j)=0 := by
    change (1/2-2*b)*⟪x,K (J (F.basis j)) u x⟫_ℝ =0
    rw [show ⟪x,K (J (F.basis j)) u x⟫_ℝ =⟪K (J (F.basis j)) u x,x⟫_ℝ from real_inner_comm _ _]
    exact weighted_diagonal F hE hu hJ hU (F.eigen i) (F.eigen j)
  rw [show 1/2-b-b=1/2-2*b by ring]
  change M v=0
  rw [← F.basis.sum_repr v,map_sum]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul,hm,smul_zero]

theorem shifted_trace (B : ((Space d) →L[ℝ] (Space d))) :
    operatorTrace ((B-(1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d)).comp (B-(1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d)))=
      operatorTrace ((1/16:ℝ) • ContinuousLinearMap.id ℝ (Space d))-operatorTrace (weightedOperator B) := by
  have he : (B-(1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d)).comp (B-(1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d))=
      (1/16:ℝ) • ContinuousLinearMap.id ℝ (Space d)-weightedOperator B := by
    ext w : 1
    simp only [weightedOperator,ContinuousLinearMap.comp_apply,smul_apply,sub_apply,ContinuousLinearMap.id_apply,map_sub,map_smul]
    module
  rw [he]
  exact map_sub (LinearMap.trace ℝ (Space d)) _ _

theorem square_sum_trace {ι : Type*} [Fintype ι] (F : OrthonormalBasis ι ℝ (Space d)) (L : ((Space d) →L[ℝ] (Space d)))
    (hs : ∀ v w, ⟪L v,w⟫_ℝ =⟪v,L w⟫_ℝ) :
    (∑ i : ι × ι, (operatorEntry F L i.1 i.2)^2)=operatorTrace (L.comp L) := by
  have he (i j : ι) : operatorEntry F L j i=operatorEntry F L i j := by
    change ⟪F j,L (F i)⟫_ℝ =⟪F i,L (F j)⟫_ℝ
    rw [← hs,real_inner_comm]
  rw [operatorTrace_in_basis F,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [operatorEntry_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [he j i,sq]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
variable {d : ℕ}

theorem killing_trace_rigidity {W : Set (Space d)} {B : (Space d) → ((Space d) →L[ℝ] (Space d))} (hW : IsOpen W) (hB : DifferentiableOn ℝ B W)
    (hs : ∀ x ∈ W, ∀ a b, ⟪B x a,b⟫_ℝ =⟪a,B x b⟫_ℝ)
    (hk : ∀ x ∈ W, ∀ v, squareValue (fderiv ℝ B x v) v=0)
    (htr : ∀ x ∈ W, ∀ v, operatorTrace (weightDerivative (B x) (fderiv ℝ B x v))=0)
    {p : (Space d)} (hp : p ∈ W) : fderiv ℝ B p=0 := by
  let D : ((Space d) →L[ℝ] (Space d)) := (1/4:ℝ) • ContinuousLinearMap.id ℝ (Space d)
  let L := fun x ↦ B x-D
  have dL (x : (Space d)) (hx : x ∈ W) : HasFDerivAt L (fderiv ℝ B x) x := (hB.differentiableAt (hW.mem_nhds hx)).hasFDerivAt.sub_const D
  have hL (x : (Space d)) (hx : x ∈ W) (a b : (Space d)) : ⟪L x a,b⟫_ℝ =⟪a,L x b⟫_ℝ := by
    simp only [L,D,sub_apply,smul_apply,ContinuousLinearMap.id_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hs x hx]
  obtain ⟨δ,hδ,hδW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hp)
  let V := ball p δ
  have hpV : p ∈ V := mem_ball_self hδ
  have hc (x : (Space d)) (hx : x ∈ V) (y : (Space d)) (hy : y ∈ V) : squareValue (L y) (y-x)=squareValue (L x) (y-x) :=
    killing_chord isOpen_ball (convex_ball _ _) (fun q hq ↦ (dL q (hδW hq)).differentiableAt.differentiableWithinAt)
      (fun q hq v ↦ by rw [(dL q (hδW hq)).fderiv]; exact hk q (hδW hq) v) hx hy
  let F := EuclideanSpace.basisFun (Fin d) ℝ
  ext v : 1
  let ℓ := fun t : ℝ ↦ p+t • v
  have dl (t : ℝ) : HasDerivAt ℓ v t := by
    simpa only [ℓ,zero_add,one_smul,id_eq] using (hasDerivAt_const t p).fun_add ((hasDerivAt_id t).smul_const v)
  have hl₀ : ℓ 0=p := by simp [ℓ]
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ℓ t ∈ V := (dl 0).continuousAt (isOpen_ball.mem_nhds (hl₀.symm ▸ hpV))
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hnear
  have hrW (t : ℝ) (ht : t ∈ ball (0:ℝ) r) : ℓ t ∈ W := hδW (hrV ht)
  let T := fun t ↦ operatorTrace (weightedOperator (B (ℓ t)))
  have hdt (t : ℝ) (ht : t ∈ ball (0:ℝ) r) : HasDerivAt T 0 t := by
    have h := (hB.differentiableAt (hW.mem_nhds (hrW t ht))).hasFDerivAt.comp_hasDerivAt t (dl t)
    have H := hasDerivAt_operatorTrace F (hasDerivAt_weightedOperator h)
    change HasDerivAt T (operatorTrace (weightDerivative (B (ℓ t)) (fderiv ℝ B (ℓ t) v))) t at H
    rwa [htr _ (hrW t ht) v] at H
  have hT (t : ℝ) (ht : t ∈ ball (0:ℝ) r) : T t=T 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun s hs ↦ (hdt s hs).differentiableAt.differentiableWithinAt) (fun {s} hs ↦ (hdt s hs).deriv) ht (mem_ball_self hr)
  let f := fun (i : Fin d × Fin d) (t : ℝ) ↦ operatorEntry F (L (ℓ t)) i.1 i.2
  have hf (i : Fin d × Fin d) : PolynomialGerm (f i) :=
    (polynomial_entry isOpen_ball hc (fun x hx ↦ hL x (hδW hx)) hpV v (F i.2) (F i.1)).congr
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hc' : ∀ᶠ t in 𝓝 (0:ℝ), ∑ i, (f i t)^2=operatorTrace ((1/16:ℝ) • ContinuousLinearMap.id ℝ (Space d))-T 0 := by
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
    change (∑ i : Fin d × Fin d, (operatorEntry F (L (ℓ t)) i.1 i.2)^2)=_
    rw [square_sum_trace F _ (hL _ (hrW t ht)),shifted_trace]
    exact congrArg (_-·) (hT t ht)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, f i t=f i 0 := eventually_all.mpr fun i ↦ PolynomialGerm.constant_of_square_sum f hf _ hc' i
  have hconst : (L ∘ ℓ) =ᶠ[𝓝 (0:ℝ)] (fun _ ↦ L p) := by
    filter_upwards [he] with t ht
    apply sub_eq_zero.mp
    apply operator_zero_of_entries F
    intro i j
    have h := ht (i,j)
    change operatorEntry F (L (ℓ t)) i j=operatorEntry F (L (ℓ 0)) i j at h
    rw [hl₀] at h
    simpa only [operatorEntry,sub_apply,inner_sub_right,sub_eq_zero,Function.comp_apply] using h
  have h' : HasDerivAt (L ∘ ℓ) (fderiv ℝ B p v) 0 := by
    have H := (dL (ℓ 0) (hl₀.symm ▸ hp)).comp_hasDerivAt (0:ℝ) (dl 0)
    simpa only [hl₀] using H
  exact h'.unique ((hasDerivAt_const 0 (L p)).congr_of_eventuallyEq hconst)

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.FixedAxis
variable {d : ℕ}

theorem constant_slice {W : Set (Space d)} {C : (Space d) → (Cubic d)} {u : (Space d)} (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C W)
    (hQ : QuarticOn W C) (he : ∀ x ∈ W, K (C x) u u=u)
    (hU : ∀ x ∈ W, fderiv ℝ C x u=0) (hF : ∀ x ∈ W, Nonempty (SliceFrame (C x) u))
    {p : (Space d)} (hp : p ∈ W) (v w : (Space d)) : K (fderiv ℝ C p v) u w=0 := by
  let B := fun x ↦ sliceMap u (C x)
  have dB (x : (Space d)) (hx : x ∈ W) : HasFDerivAt B ((sliceMap u).comp (fderiv ℝ C x)) x :=
    (sliceMap u).hasFDerivAt.comp x ((hC.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hJ (x : (Space d)) (hx : x ∈ W) (l : (Space d)) : K (fderiv ℝ C x l) u u=0 := by
    let L := (ContinuousLinearMap.apply ℝ (Space d) u).comp (sliceMap u)
    have h : HasFDerivAt (L ∘ C) (L.comp (fderiv ℝ C x)) x :=
      L.hasFDerivAt.comp x ((hC.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hh : L ∘ C =ᶠ[𝓝 x] (fun _ ↦ u) := (show ∀ᶠ y in 𝓝 x, y ∈ W from hW.mem_nhds hx).mono fun y hy ↦ he y hy
    exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const u x).congr_of_eventuallyEq hh)) l
  have hk (x : (Space d)) (hx : x ∈ W) (l : (Space d)) : squareValue (fderiv ℝ B x l) l=0 := by
    rw [(dB x hx).fderiv]
    exact (diagonal_identities (hF x hx).some (hQ hx) (he x hx) (hJ x hx) (hU x hx) l).1
  have htr (x : (Space d)) (hx : x ∈ W) (l : (Space d)) : operatorTrace (weightDerivative (B x) (fderiv ℝ B x l))=0 := by
    rw [(dB x hx).fderiv]
    exact trace_rate_zero (hF x hx).some (hQ hx) (he x hx) (hJ x hx) (hU x hx) l
  have hz := killing_trace_rigidity hW (fun x hx ↦ (dB x hx).differentiableAt.differentiableWithinAt)
    (fun x _ a b ↦ K_selfAdjoint (C x) u a b) hk htr hp
  rw [(dB p hp).fderiv] at hz
  exact DFunLike.congr_fun (DFunLike.congr_fun hz v) w

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.LiftedSection
variable {d : ℕ} (S : LiftedSection d)

theorem idempotent_slice (p w : (Space d)) : K (S.field p) (S.idempotent p) w=S.axisSlice p w := by
  change K (S.field p) ((S.a p)⁻¹ • S.axis p) w=K ((S.a p)⁻¹ • S.field p) (S.axis p) w
  rw [K_smul_left,K_smul_coeff]

theorem idempotent_square {p : (Space d)} (hp : p ∈ S.domain) :
    K (S.field p) (S.idempotent p) (S.idempotent p)=S.idempotent p := by
  rw [S.idempotent_slice,idempotent,map_smul]
  change (S.a p)⁻¹ • K (S.cubic p) (S.axis p) (S.axis p)=(S.a p)⁻¹ • S.axis p
  rw [S.normalized_axis hp,one_smul]

theorem idempotent_frame {p : (Space d)} (hp : p ∈ S.domain) (hm : S.Maximizes p) :
    Nonempty (FixedAxis.SliceFrame (S.field p) (S.idempotent p)) := by
  obtain ⟨n,⟨F⟩⟩ := S.exists_ruling_frame hp hm
  refine ⟨n,F.basis,F.value,fun i ↦ (S.idempotent_slice p _).trans (F.eigen i),?_⟩
  intro i
  by_cases hi : i=F.axial
  · subst i
    have h := (F.eigen F.axial).symm
    rw [F.axis_eq] at h
    change F.value F.axial • S.axis p=K (S.cubic p) (S.axis p) (S.axis p) at h
    rw [S.normalized_axis hp] at h
    have hz : (F.value F.axial-1) • S.axis p=0 := by rw [sub_smul,h,sub_self]
    have hn : S.axis p≠0 := norm_ne_zero_iff.mp (by rw [S.unit p hp]; norm_num)
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)).le
  · linarith [(F.bounds i hi).2]

end EuclideanMidpointRigidity.LiftedSection

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem inactive_exchange {W : Set (Space d)} {C : (Space d) → (Cubic d)} {b : (Space d) → (Space d)} (hW : IsOpen W)
    (hC : ContDiffOn ℝ ∞ C W) (hb : ContDiffOn ℝ ∞ b W) (hI : ∀ q ∈ W, fderiv ℝ C q (b q)=0)
    {p : (Space d)} (hp : p ∈ W) :
    fderiv ℝ (fderiv ℝ C) p (b p)= -(fderiv ℝ C p).comp (fderiv ℝ b p) := by
  let J := fderiv ℝ C
  have hc := hC.contDiffAt (hW.mem_nhds hp)
  have hJ : DifferentiableAt ℝ J p := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hg : (fun y ↦ J y (b y)) =ᶠ[𝓝 p] (fun _ ↦ 0) :=
    (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono hI
  have hz : fderiv ℝ (fun y ↦ J y (b y)) p=0 := hg.fderiv_eq.trans (hasFDerivAt_const (0:(Cubic d)) p).fderiv
  ext v : 1
  have h := directions.directional_apply hJ ((hb.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)) v
  rw [directional,hz,zero_apply] at h
  change 0=(fderiv ℝ J p v) (b p)+J p (fderiv ℝ b p v) at h
  rw [(hc.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) (b p) v]
  exact eq_neg_of_add_eq_zero_left h.symm

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem stationary_segment {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Set (Space d)} {f : (Space d) → Y} {u : (Space d)} (hW : IsOpen W) (hc : Convex ℝ W) (hf : ContDiffOn ℝ ∞ f W)
    (hz : ∀ x ∈ W, fderiv ℝ f x u=0) {x : (Space d)} {t : ℝ} (hx : x ∈ W) (ht : x+t • u ∈ W) : f (x+t • u)=f x := by
  let line := fun s : ℝ ↦ x+s • (t • u)
  have hline (s : ℝ) (hs : s ∈ Icc 0 1) : line s ∈ W := by
    have h := hc hx ht (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    convert h using 1 <;> dsimp [line] <;> module
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 1) : HasDerivAt (f ∘ line) 0 s := by
    have hl : HasDerivAt line (t • u) s := by
      simpa [line] using ((hasDerivAt_id s).smul_const (t • u)).const_add x
    have h := ((hf.contDiffAt (hW.mem_nhds (hline s hs))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hl
    simpa only [map_smul,hz _ (hline s hs),smul_zero] using h
  have h := constant_of_has_deriv_right_zero (HasDerivAt.continuousOn hdiff) (fun y hy ↦ (hdiff y (mem_Icc_of_Ico hy)).hasDerivWithinAt)
    1 (right_mem_Icc.mpr (by norm_num))
  simpa [Function.comp_def,line] using h

theorem stationary_field_jet {W : Set (Space d)} {C : (Space d) → Cubic d} {u : (Space d)} (hW : IsOpen W) (hc : Convex ℝ W)
    (hC : ContDiffOn ℝ ∞ C W) (hz : ∀ x ∈ W, fderiv ℝ C x u=0)
    {x : (Space d)} {t : ℝ} (hx : x ∈ W) (ht : x+t • u ∈ W) :
    C (x+t • u)=C x ∧ fderiv ℝ C (x+t • u)=fderiv ℝ C x := by
  refine ⟨stationary_segment hW hc hC hz hx ht,?_⟩
  apply stationary_segment hW hc (hC.fderiv_of_isOpen hW (by simp)) _ hx ht
  intro y hy
  have h := inactive_exchange hW hC (contDiffOn_const (c := u)) hz hy
  simpa using h

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
open Endpoint
namespace RealizedChord
variable {d : ℕ} {Ω W : Set (Space d)} {C : Space d → Cubic d} {σ r : ℝ} {p u : Space d} {h : ℝ}
  {B : Space d →L[ℝ] Space d} {F : SmoothEndpointFamily C σ p r}
variable (J : RealizedChord Ω C σ p u h B F)
include J

theorem trial_data (hW : IsOpen W) (hc : Convex ℝ W) (hC : ContDiffOn ℝ ∞ C W) (hp : p ∈ W)
    (hi : ∀ t : UnitInterval, axialPosition p u h t ∈ W) (inactive : ∀ x ∈ W, fderiv ℝ C x u=0) :
    let q := chordEnds p u h
    ∀ᶠ v in 𝓝 (0:(Space d)), ∀ t : UnitInterval,
      F.force (F.shiftPath q v t)= -σ • ((chordSpeed h t)^2 • K (C (p+v)) u u) ∧
      ∀ Y : (PhaseCurve d), pathForceDerivative F.force F.smoothForce (F.shiftPath q v) Y t=
        -σ • ((chordSpeed h t)^2 • K (fderiv ℝ C (p+v) (Y t).1) u u+
          (2*chordSpeed h t) • K (C (p+v)) u (Y t).2) := by
  let q := chordEnds p u h
  have hv : Tendsto (F.shiftPath q) (𝓝 0) (𝓝 (F.phase q)) := F.shiftPath_zero q ▸ (F.continuous_shiftPath q).continuousAt
  have hm : range (F.phase q) ⊆ Prod.fst ⁻¹' W := by
    rintro _ ⟨t,rfl⟩
    rw [J.path_eq]
    exact hi t
  have hn := hv (ContinuousMap.eventually_range_subset (hW.preimage continuous_fst) hm)
  have hp' : ∀ᶠ v in 𝓝 (0:(Space d)), p+v ∈ W := (continuous_const.add continuous_id).continuousAt (hW.mem_nhds (by simpa using hp : p+0 ∈ W))
  filter_upwards [F.eventually_force_germ J.mem,hn,hp'] with v hg hm hpv
  intro t
  let k := chordSpeed h t
  let s := chordParameter h t
  have eq : F.shiftPath q v t=(p+v+s • u,k • u) := by
    rw [F.shiftPath_apply,J.path_eq]
    simp only [axialPosition,axialVelocity,Prod.mk_add_mk,add_zero,s,k]
    abel
  have hpos := hm (mem_range_self t)
  rw [eq] at hpos
  have hf := stationary_field_jet hW hc hC inactive hpv hpos
  have h₁ := (hg t).self_of_nhds
  have h₂ := (hg t).fderiv_eq (𝕜 := ℝ)
  constructor
  · change F.force (F.shiftPath q v t)=_
    rw [h₁,eq]
    simp only [geodesicForce,K_smul_left,K_smul_right,smul_smul,hf.1,k,pow_two]
  · intro Y
    rw [pathForceDerivative_apply,h₂,eq,fderiv_geodesicForce_apply σ _ _ (hC.contDiffAt (hW.mem_nhds hpos))]
    simp only [firstForceJet,firstProduct,Prod.fst,Prod.snd,hf.1,hf.2,k,K_smul_left,K_smul_right,smul_smul,pow_two]

theorem trial_comparison (hW : IsOpen W) (hc : Convex ℝ W) (hC : ContDiffOn ℝ ∞ C W) (hp : p ∈ W)
    (hi : ∀ t : UnitInterval, axialPosition p u h t ∈ W) (inactive : ∀ x ∈ W, fderiv ℝ C x u=0) (j : (Space d) × (Space d)) :
    let q := chordEnds p u h
    ∃ L : ℝ, 0≤ L ∧ ∀ᶠ v in 𝓝 (0:(Space d)), ‖F.shiftResponse q v j-F.variation (q+(v,v)) j‖≤
      L*‖K (C (p+v)) u u-K (C p) u u‖ := by
  let q := chordEnds p u h
  have hD := J.trial_data hW hc hC hp hi inactive
  have h₀ (t : UnitInterval) : F.force (F.phase q t)= -σ • ((chordSpeed h t)^2 • K (C p) u u) := by
    simpa only [F.shiftPath_zero,add_zero] using (hD.self_of_nhds t).1
  obtain ⟨K₀,hK,hb⟩ := F.shifted_comparison J.mem j
  let w := chordWeight h J.positive
  refine ⟨K₀*(|σ| * ‖w‖),by positivity,?_⟩
  filter_upwards [hb,hD] with v hv hs
  apply hv.trans
  rw [mul_assoc K₀]
  apply mul_le_mul_of_nonneg_left _ hK
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖F.force (F.shiftPath q v t)-F.force (F.phase q t)‖≤_
  rw [(hs t).1,h₀,← smul_sub,← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_neg]
  have hw : ‖(chordSpeed h t)^2‖≤‖w‖ := w.norm_coe_le_norm t
  calc
    _ ≤ |σ| * (‖w‖*‖K (C (p+v)) u u-K (C p) u u‖) := by gcongr
    _ = _ := by ring

end RealizedChord
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
open Endpoint
variable {d : ℕ}

namespace OrientedEndpointChart
variable {Ω : Set (Space d)} {C : Space d → Cubic d} {p u : Space d} {h : ℝ} {B : Space d →L[ℝ] Space d} (D : OrientedEndpointChart C p)

def observation (u : (Space d)) (h : ℝ) (hh : 0< h) (j : ((Space d) × (Space d))) (v : (Space d)) : ((Space d) →L[ℝ] (Space d)) →L[ℝ] (Space d) :=
  midpointEvaluation.comp (((D.plus.shiftJacobian (chordEnds p u h) v).inverse).comp
    (greenOperator.comp (weightedPosition h hh (D.minus.shiftResponse (chordEnds p (-u) h) v j))))

variable (J : RealizedChord Ω C 1 p u h B D.plus) (N : RealizedChord Ω C (-1) p (-u) h B D.minus)
include J N

theorem observation_continuous (j : ((Space d) × (Space d))) : ContinuousAt (D.observation u h J.positive j) 0 := by
  have hm : ContinuousAt (fun v ↦ D.minus.shiftResponse (chordEnds p (-u) h) v j) 0 :=
    (D.minus.continuousAt_shiftInverse N.mem).clm_apply continuousAt_const
  exact continuousAt_const.clm_comp ((D.plus.continuousAt_shiftInverse J.mem).clm_comp
    (continuousAt_const.clm_comp ((weightedPosition h J.positive).continuous.continuousAt.comp hm)))

theorem observation_kernel (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) {z o : (Space d)} {b c : ℝ} (hz : B z=b • z) (ho : B o=c • o)
    (M : ((Space d) →L[ℝ] (Space d))) (hm : D.observation u h J.positive ((centeredProfile (1-2*b) h).ends h z) 0 M=0) :
    VanishingResponse (1-2*c) h (fun s ↦ ⟪o,M z⟫_ℝ *centeredCoordinate (1-2*b) h s) := by
  let q := chordEnds p u h
  let q' := chordEnds p (-u) h
  let T := centeredProfile (1-2*b) h
  let j := T.ends h z
  let Z := D.minus.shiftResponse q' 0 j
  let src := weightedPosition h J.positive Z M
  let Y := (D.plus.shiftJacobian q 0).inverse (greenOperator src)
  have hh := (D.plus.shiftJacobian_zero J.mem).self_apply_inverse (greenOperator src)
  change fderiv ℝ (dirichletInput greenOperator D.plus.force) (D.plus.shiftPath q 0) Y=greenOperator src at hh
  rw [D.plus.shiftPath_zero,dirichletInput_derivative] at hh
  change Y-greenOperator (D.plus.linearForce q Y)=greenOperator src at hh
  have he : Y=greenOperator (src+D.plus.linearForce q Y) := by rw [map_add]; exact sub_eq_iff_eq_add.mp hh
  have eqn (t : UnitInterval) : ⟪o,src t⟫_ℝ =(chordSpeed h t)^2*(⟪o,M z⟫_ℝ *centeredCoordinate (1-2*b) h (chordParameter h t)) := by
    rw [show src=weightedPosition h J.positive Z M from rfl,weightedPosition_apply]
    dsimp only [Z]
    rw [D.minus.shiftResponse_zero N.mem]
    dsimp only [j,ChordProfile.ends]
    rw [N.profile hΩ hC z hz T t]
    simp only [centeredProfile,real_inner_smul_right,map_smul,T,Prod.fst]
    ring
  obtain ⟨X,V,hsol,hval⟩ := J.forced_projection hΩ hC ho Y src he (fun s ↦ ⟪o,M z⟫_ℝ *centeredCoordinate (1-2*b) h s) eqn
  change midpointEvaluation Y=0 at hm
  exact ⟨X,V,hsol,by rw [hval,hm,inner_zero_right]⟩

theorem observation_difference {W : Set (Space d)} (hW : IsOpen W) (hc : Convex ℝ W) (hC : ContDiffOn ℝ ∞ C W) (hp : p ∈ W)
    (hi : ∀ t : UnitInterval, axialPosition p u h t ∈ W) (hn : ∀ t : UnitInterval, axialPosition p (-u) h t ∈ W)
    (hz : ∀ x ∈ W, fderiv ℝ C x u=0) (j : ((Space d) × (Space d))) :
    let q := chordEnds p u h
    let q' := chordEnds p (-u) h
    ∀ᶠ v in 𝓝 (0:(Space d)), (2:ℝ) • D.observation u h J.positive j v (Horizontal.spatialSlice (fderiv ℝ C (p+v)) u)=
      midpointEvaluation (D.minus.shiftResponse q' v j-D.plus.shiftResponse q v j) := by
  let q := chordEnds p u h
  let q' := chordEnds p (-u) h
  have hz' (x : (Space d)) (hx : x ∈ W) : fderiv ℝ C x (-u)=0 := by simp [hz x hx]
  filter_upwards [J.trial_data hW hc hC hp hi hz,N.trial_data hW hc hC hp hn hz',
    D.plus.eventually_shift_regular J.mem,D.minus.eventually_shift_regular N.mem] with v a b hA hB
  let A := D.plus.shiftJacobian q v
  let Z := D.minus.shiftResponse q' v j
  let X := D.plus.shiftResponse q v j
  let R := Horizontal.spatialSlice (fderiv ℝ C (p+v)) u
  let F := weightedPosition h J.positive Z R
  have hforce : pathForceDerivative D.minus.force D.minus.smoothForce (D.minus.shiftPath q' v) Z-
      pathForceDerivative D.plus.force D.plus.smoothForce (D.plus.shiftPath q v) Z=(2:ℝ) • F := by
    ext t : 1
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply]
    change pathForceDerivative D.minus.force D.minus.smoothForce (D.minus.shiftPath q' v) Z t-
      pathForceDerivative D.plus.force D.plus.smoothForce (D.plus.shiftPath q v) Z t=(2:ℝ) • weightedPosition h J.positive Z R t
    rw [(a t).2 Z,(b t).2 Z,weightedPosition_apply]
    change _=(2:ℝ) • (chordSpeed h t^2 • K (fderiv ℝ C (p+v) (Z t).1) u u)
    simp only [K_neg_left,K_neg_right,neg_neg,one_smul,neg_smul,smul_neg]
    module
  have hZ := hB.self_apply_inverse (affinePhaseMap j)
  have hX := hA.self_apply_inverse (affinePhaseMap j)
  change (D.minus.shiftJacobian q' v) Z=affinePhaseMap j at hZ
  change A X=affinePhaseMap j at hX
  have hdiff : A (Z-X)=(2:ℝ) • greenOperator F := by
    rw [map_sub,hX,← hZ]
    dsimp only [A,SmoothEndpointFamily.shiftJacobian]
    rw [dirichletInput_derivative greenOperator D.plus.force D.plus.smoothForce,dirichletInput_derivative greenOperator D.minus.force D.minus.smoothForce]
    change (Z-greenOperator _)-(Z-greenOperator _)=(2:ℝ) • greenOperator F
    rw [← map_smul,← hforce,map_sub]
    abel_nf
    rw [add_comm]
    rfl
  have hId := congrArg A.inverse hdiff
  rw [hA.inverse_apply_self,map_smul] at hId
  change (2:ℝ) • midpointEvaluation (A.inverse (greenOperator F))=midpointEvaluation (Z-X)
  rw [hId,map_smul]

end OrientedEndpointChart
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity.OrientedEndpointChart
variable {d : ℕ} {Ω W : Set (Space d)} {C : Space d → Cubic d} {p u : Space d} {h : ℝ}
  {B : Space d →L[ℝ] Space d} (D : OrientedEndpointChart C p)

theorem observation_bound (J : RealizedChord Ω C 1 p u h B D.plus) (N : RealizedChord Ω C (-1) p (-u) h B D.minus)
    (hd : chordEnds p u h ∈ D.domain)
    (hW : IsOpen W) (hc : Convex ℝ W) (hC : ContDiffOn ℝ ∞ C W) (hp : p ∈ W)
    (hi : ∀ t : UnitInterval, axialPosition p u h t ∈ W) (hn : ∀ t : UnitInterval, axialPosition p (-u) h t ∈ W)
    (hz : ∀ x ∈ W, fderiv ℝ C x u=0) (j : (Space d) × (Space d)) (hj : j.swap= -j) :
    ∃ L : ℝ, 0≤ L ∧ ∀ᶠ v in 𝓝 (0:(Space d)),
      ‖D.observation u h J.positive j v (Horizontal.spatialSlice (fderiv ℝ C (p+v)) u)‖≤
      L*‖K (C (p+v)) u u-K (C p) u u‖ := by
  let q := chordEnds p u h
  let q' := chordEnds p (-u) h
  let mid := midpointEvaluation (d := d)
  have hneg (x : (Space d)) (hx : x ∈ W) : fderiv ℝ C x (-u)=0 := by simp [hz _ hx]
  obtain ⟨a,ha,hA⟩ := J.trial_comparison hW hc hC hp hi hz j
  obtain ⟨b,hb,hB⟩ := N.trial_comparison hW hc hC hp hn hneg j
  have hnear : ∀ᶠ v in 𝓝 (0:(Space d)), q+(v,v) ∈ D.domain :=
    (continuous_const.add (continuous_id.prodMk continuous_id)).continuousAt (D.isOpen.mem_nhds (by change q+(0 : (Space d) × (Space d)) ∈ D.domain; rwa [add_zero] : q+(0,0) ∈ D.domain))
  refine ⟨‖mid‖*(a+b),mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (add_nonneg ha hb),?_⟩
  filter_upwards [hA,hB,hnear,D.observation_difference J N hW hc hC hp hi hn hz j] with v eq₁ eq₂ hq hdiff
  let X := D.plus.shiftResponse q v j
  let Z := D.minus.shiftResponse q' v j
  let Y := D.plus.variation (q+(v,v)) j
  let V := D.minus.variation (q'+(v,v)) j
  let R := Horizontal.spatialSlice (fderiv ℝ C (p+v)) u
  let Q := K (C (p+v)) u u-K (C p) u u
  have hj' : j.2= -j.1 := congrArg Prod.fst hj
  have hv := D.variation_law hq j
  rw [hj,hj',add_neg_cancel] at hv
  have he : (q+(v,v)).swap=q'+(v,v) := by change q.swap+(v,v)=_; rw [chordEnds_swap]
  rw [he] at hv
  change mid Y+mid (fderiv ℝ D.minus.phase (q'+(v,v)) (-j))=0 at hv
  rw [map_neg,map_neg,← sub_eq_add_neg,sub_eq_zero] at hv
  change mid Y=mid V at hv
  have hmid : mid (Z-X)=mid ((Z-V)-(X-Y)) := by
    simp only [map_sub,hv]; abel
  have hb' : ‖Z-V‖≤ b*‖Q‖ := by simpa only [K_neg_left,K_neg_right,neg_neg] using eq₂
  have ha' : ‖X-Y‖≤ a*‖Q‖ := eq₁
  change (2:ℝ) • D.observation u h J.positive j v R=mid (Z-X) at hdiff
  have hh := congrArg norm (hdiff.trans hmid)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  have hbound := mid.le_opNorm ((Z-V)-(X-Y))
  have hs := (norm_sub_le _ _).trans (add_le_add hb' ha')
  have hfinal := hbound.trans (mul_le_mul_of_nonneg_left hs (ContinuousLinearMap.opNorm_nonneg mid))
  change ‖D.observation u h J.positive j v R‖≤‖mid‖*(a+b)*‖Q‖
  linarith only [hh,hfinal,norm_nonneg (D.observation u h J.positive j v R)]

end EuclideanMidpointRigidity.OrientedEndpointChart

end
end

section

noncomputable section
open Filter
open scoped Topology
namespace EuclideanMidpointRigidity.Endpoint
open RealJet

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private def cubicTest (k : ℝ) := 54*k^3-149*k^2+72*k-1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private def fifthTest (k : ℝ) := -11682*k^5+42793*k^4-42424*k^3+19738*k^2-4470*k+69

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem jet_five (η k : ℝ) : (firstTiltJet η k).coeff 5=10*(η+5*k-2) := by norm_num [firstTiltJet,boundary,sub,atMinus,atMid,mul,halfSum,coord,forced,one, productCoeff,Finset.sum_range_succ,Nat.choose,coordinateCoeff,solutionCoeff,oneCoeff,atMidCoeff,cubicTest,fifthTest] <;> ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem jet_seven (k : ℝ) : (firstTiltJet (2-5*k) k).coeff 7=14*cubicTest k := by norm_num [firstTiltJet,boundary,sub,atMinus,atMid,mul,halfSum,coord,forced,one, productCoeff,Finset.sum_range_succ,Nat.choose,coordinateCoeff,solutionCoeff,oneCoeff,atMidCoeff,cubicTest,fifthTest] <;> ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem jet_nine (k : ℝ) : (firstTiltJet (2-5*k) k).coeff 9=12*fifthTest k+168*(2-5*k)^2*cubicTest k := by norm_num [firstTiltJet,boundary,sub,atMinus,atMid,mul,halfSum,coord,forced,one, productCoeff,Finset.sum_range_succ,Nat.choose,coordinateCoeff,solutionCoeff,oneCoeff,atMidCoeff,cubicTest,fifthTest] <;> ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem firstTilt_detects (η k : ℝ) :
    ¬∀ᶠ h in 𝓝[>] (0:ℝ), VanishingResponse η h (centeredCoordinate k h) := by
  intro H
  have h₅ := firstTiltJet_law η k H 5
  rw [jet_five] at h₅
  have hη : η=2-5*k := by linarith
  subst η
  have h₇ := firstTiltJet_law _ k H 7
  have h₉ := firstTiltJet_law _ k H 9
  rw [jet_seven] at h₇
  have hc : cubicTest k=0 := by linarith only [h₇]
  rw [jet_nine,hc] at h₉
  have hf : fifthTest k=0 := by linarith only [h₉]
  have h : (-(11048535463032:ℝ))=0 := by
    dsimp [cubicTest,fifthTest] at hc hf
    linear_combination (-78039597271191+428399659781328*k-993961922402791*k^2+1175180510583650*k^3-343175023259640*k^4)*hc+
      (-1291132358467+3998391608110*k-1586325223080*k^2)*hf
  norm_num at h

end EuclideanMidpointRigidity.Endpoint

end
end

section

noncomputable section
open Set Filter Metric
open scoped Topology
namespace EuclideanMidpointRigidity
variable {X M Y Z : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]

theorem finite_observation_bound {ι : Type*} [Fintype ι] {l : Filter X}
    (A : ι → X → M →L[ℝ] Y) (T : ι → M →L[ℝ] Y) (R : X → M) (q : X → Z)
    (hc : ∀ i, Tendsto (A i) l (𝓝 (T i))) (hj : ∀ m, (∀ i, T i m=0) → m=0)
    (hb : ∀ i, ∃ K : ℝ, 0≤ K ∧ ∀ᶠ x in l, ‖A i x (R x)‖≤ K*‖q x‖) :
    ∃ L : ℝ, 0≤ L ∧ ∀ᶠ x in l, ‖R x‖≤ L*‖q x‖ := by
  classical
  let P : M →ₗ[ℝ] (ι → Y) := LinearMap.pi fun i ↦ (T i).toLinearMap
  have hP : Function.Injective P := by
    intro a b h
    apply sub_eq_zero.mp (hj (a-b) _)
    intro i
    rw [map_sub,sub_eq_zero]
    exact congrFun h i
  obtain ⟨c,hc₀,hanti⟩ := P.injective_iff_antilipschitz.mp hP
  have hc' : 0<(c:ℝ) := hc₀
  let δ : ℝ := 1/(2*c)
  have hδ : 0<δ := by dsimp [δ]; positivity
  choose K hK hh using hb
  let B := ∑ i, K i
  have hB : 0≤ B := Finset.sum_nonneg fun i _ ↦ hK i
  have close (i : ι) : ∀ᶠ x in l, ‖A i x-T i‖<δ := by
    have ht : ∀ᶠ x in l, A i x ∈ ball (T i) δ := (hc i) (ball_mem_nhds (T i) hδ)
    exact ht.mono fun x hx ↦ by simpa only [mem_ball,dist_eq_norm] using hx
  refine ⟨2*c*B,by positivity,?_⟩
  filter_upwards [eventually_all.mpr close,eventually_all.mpr hh] with x hsmall hmeas
  have h₁ : ‖R x‖≤ c*‖P (R x)‖ := by simpa [dist_eq_norm] using hanti.le_mul_dist (R x) 0
  have h₂ : ‖P (R x)‖≤δ*‖R x‖+B*‖q x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have ht := (A i x-T i).le_opNorm (R x)
    have hi : K i≤ B := Finset.single_le_sum (fun j _ ↦ hK j) (Finset.mem_univ i)
    change ‖T i (R x)‖≤_
    calc
      _ ≤ ‖T i (R x)-A i x (R x)‖+‖A i x (R x)‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := by
        rw [norm_sub_rev]
        exact add_le_add (ht.trans (mul_le_mul_of_nonneg_right (hsmall i).le (norm_nonneg _)))
          ((hmeas i).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ hc'.le)
  have he : (c:ℝ)*δ=1/2 := by dsimp [δ]; field_simp <;> ring
  nlinarith only [h₃,congrArg (fun s : ℝ ↦ s*‖R x‖) he]

theorem local_zero_of_derivative_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p : E} (h₀ : f p=0) (K : ℝ)
    (h : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖≤ K*‖f x‖) :
    ∀ᶠ x in 𝓝 p, f x=0 := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [ball_mem_nhds p hr] with x hx
  let v := x-p
  let g := fun t : ℝ ↦ p+t • v
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : g t ∈ ball p r := by
    have hs := (convex_ball p r) (mem_ball_self hr) hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hs using 1 <;> dsimp [g,v] <;> module
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (f ∘ g) (fderiv ℝ f (g t) v) t := by
    have dg : HasDerivAt g v t := by simpa [g] using ((hasDerivAt_id t).smul_const v).const_add p
    exact (hU (he t ht)).1.hasFDerivAt.comp_hasDerivAt t dg
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := f ∘ g) (K := K*‖v‖)
    (HasDerivAt.continuousOn hd) (fun t ht ↦ (hd t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
    (by simp [g,h₀]) (fun t ht ↦ by
      have H := (fderiv ℝ f (g t)).le_opNorm v
      exact H.trans ((mul_le_mul_of_nonneg_right (hU (he t (mem_Icc_of_Ico ht))).2 (norm_nonneg v)).trans_eq (by dsimp [Function.comp_def]; ring)))
    1 (right_mem_Icc.mpr (by norm_num))
  simpa [g,v] using hz

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity.HorizontalPatch
open Endpoint
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)

include H in
theorem persistent_idempotent [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) {r : ℝ} (hr : 0< r) (hsub : ball p r ⊆ S.domain)
    (hin : ∀ x ∈ ball p r, fderiv ℝ S.field x (S.idempotent p)=0) :
    ∀ᶠ x in 𝓝 p, K (S.field x) (S.idempotent p) (S.idempotent p)=S.idempotent p := by
  classical
  let u := S.idempotent p
  let W := ball p r
  have h₀ : p ∈ W := mem_ball_self hr
  let F := (S.idempotent_frame hp (H.maximizes p hp)).some
  let I := Unit ⊕ Fin F.n
  obtain ⟨D⟩ := H.charts p hp
  let R := fun v : (Space d) ↦ Horizontal.spatialSlice (fderiv ℝ S.field (p+v)) u
  let q := fun v : (Space d) ↦ K (S.field (p+v)) u u-K (S.field p) u u
  have hsmall : ∀ᶠ h in 𝓝 (0:ℝ), h*‖u‖< r := (continuous_id.mul continuous_const).continuousAt
    (Iio_mem_nhds (by simpa using hr : 0*‖u‖< r))
  have realized := S.eventually_realized_chords hp H.maximizes D
  change ∀ᶠ h in 𝓝[>] (0:ℝ), chordEnds p u h ∈ D.domain ∧ _ at realized
  have test (m : I × I) : ∃ (A : (Space d) → ((Space d) →L[ℝ] (Space d)) →L[ℝ] (Space d)), ContinuousAt A 0 ∧
      (∃ L : ℝ, 0≤ L ∧ ∀ᶠ v in 𝓝 (0:(Space d)), ‖A v (R v)‖≤ L*‖q v‖) ∧
      ∀ M : ((Space d) →L[ℝ] (Space d)), A 0 M=0 → ⟪F.basis m.2,M (F.basis m.1)⟫_ℝ =0 := by
    let b := F.eigenvalue m.1
    let c := F.eigenvalue m.2
    let k := 1-2*b
    let η := 1-2*c
    have hbad : ∃ᶠ h in 𝓝[>] (0:ℝ), ¬VanishingResponse η h (centeredCoordinate k h) := by
      simpa only [Filter.Frequently,not_not] using firstTilt_detects η k
    obtain ⟨h,hfail,⟨hd,J,N⟩,hsize⟩ := (hbad.and_eventually (realized.and (mem_nhdsWithin_of_mem_nhds hsmall))).exists
    let j := (centeredProfile k h).ends h (F.basis m.1)
    let A := D.observation u h J.positive j
    have ins (t : UnitInterval) : axialPosition p u h t ∈ W ∧ axialPosition p (-u) h t ∈ W := by
      have hb := abs_le.mpr (chordParameter_bounds J.positive.le t.property)
      have hh := (mul_le_mul_of_nonneg_right hb (norm_nonneg u)).trans_lt hsize
      simpa only [W,axialPosition,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,norm_neg,and_self] using hh
    refine ⟨A,D.observation_continuous J N j,D.observation_bound J N hd isOpen_ball (convex_ball _ _)
      (S.smooth.mono hsub) h₀ (fun t ↦ (ins t).1) (fun t ↦ (ins t).2) hin j (centered_ends ..),?_⟩
    intro M hm
    by_contra hn
    have h₁ := (S.idempotent_slice p _).symm.trans (F.eigen m.1)
    have h₂ := (S.idempotent_slice p _).symm.trans (F.eigen m.2)
    have hsol := D.observation_kernel J N S.isOpen S.smooth h₁ h₂ M hm
    apply hfail
    apply (hsol.smul (⟪F.basis m.2,M (F.basis m.1)⟫_ℝ)⁻¹).congr
    intro s _
    change _⁻¹*(_*centeredCoordinate k h s)=_
    rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  choose A hA hb hk using test
  have injective (M : ((Space d) →L[ℝ] (Space d))) (hm : ∀ i, A i 0 M=0) : M=0 := by
    have he (i : I) : M (F.basis i)=0 := by
      rw [← F.basis.sum_repr' (M (F.basis i))]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hk (i,j) M (hm (i,j)),zero_smul]
    exact ContinuousLinearMap.coe_injective (F.basis.toBasis.ext he)
  obtain ⟨K₀,_,hK⟩ := finite_observation_bound A _ R q (fun i ↦ (hA i).tendsto) injective hb
  have hnear : ∀ᶠ v in 𝓝 (0:(Space d)), p+v ∈ S.domain := (continuous_const.add continuous_id).continuousAt
    (S.isOpen.mem_nhds (by simpa using hp : p+0 ∈ S.domain))
  have hd {v : (Space d)} (hv : p+v ∈ S.domain) : HasFDerivAt q (R v) v := by
    let L := (ContinuousLinearMap.apply ℝ (Space d) u).comp (FixedAxis.sliceMap u)
    have hc := ((S.smooth.contDiffAt (S.isOpen.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
    have hshift := (hasFDerivAt_id (𝕜 := ℝ) v).const_add p
    exact (((L.hasFDerivAt.comp (p+v) hc).comp v hshift).sub_const (K (S.field p) u u))
  have hz := local_zero_of_derivative_bound (p := (0:(Space d))) (f := q) (by simp [q]) K₀
    (hnear.and hK |>.mono fun v hv ↦ ⟨(hd hv.1).differentiableAt,(hd hv.1).fderiv.symm ▸ hv.2⟩)
  have ht : Tendsto (fun x : (Space d) ↦ x-p) (𝓝 p) (𝓝 (0:(Space d))) := by
    have h : ContinuousAt (fun x : (Space d) ↦ x-p) p := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using h.tendsto
  filter_upwards [ht hz] with x hx
  have he : K (S.field x) u u=K (S.field p) u u := sub_eq_zero.mp (by simpa [q] using hx)
  exact he.trans (S.idempotent_square hp)

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem HorizontalPatch.nonzero_fixed_directions [ScalarJetAmplitude] {S : LiftedSection d} (H : HorizontalPatch S) (hne : S.domain.Nonempty)
    (axis : ∃ p ∈ S.domain, ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ S.domain ∧
      ∀ x ∈ Metric.ball p r, fderiv ℝ S.field x (S.idempotent p) = 0) :
    ∃ p ∈ S.domain, ∃ r : ℝ, 0< r ∧ ball p r ⊆ S.domain ∧ ∃ z ∈ fixedDirections S.field (ball p r), z≠0 := by
  obtain ⟨p,hp,r,hr,hsub,hin⟩ := axis
  have hnear : ∀ᶠ x in 𝓝 p, x ∈ ball p r := ball_mem_nhds p hr
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (hnear.and (H.persistent_idempotent hp hr hsub hin))
  let U := ball p s
  let a := S.a p
  let e := S.axis p
  let u := S.idempotent p
  have ha : 0< a := S.positive p hp
  have he : ‖e‖=1 := S.unit p hp
  have hne' : e≠0 := norm_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  have hue : a • u=e := by simp only [u,LiftedSection.idempotent,a,smul_smul,mul_inv_cancel₀ ha.ne',one_smul,e]
  have hU : U ⊆ S.domain := fun _ hx ↦ hsub (hball hx).1
  have hId (x : (Space d)) (hx : x ∈ U) : K (S.field x) u u=u := (hball hx).2
  have hprod (x : (Space d)) (hx : x ∈ U) : K (S.field x) e e=a • e := by
    rw [← hue,K_smul_left,K_smul_right,hId x hx]
  have hval (x : (Space d)) (hx : x ∈ U) : sectionValue S.field (fun _ ↦ e) x=a := by
    simp only [sectionValue,hprod x hx,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  have hz (x : (Space d)) (hx : x ∈ U) : fderiv ℝ S.field x u=0 := hin _ (hball hx).1
  let S' : LiftedSection d := ⟨U,S.field,fun _ ↦ e,isOpen_ball,S.smooth.mono hU,contDiffOn_const,S.equations.mono hU,
    fun _ _ ↦ he,fun x hx ↦ by rw [hval x hx]; exact hprod x hx,fun x hx ↦ (hval x hx).symm ▸ ha,by
      intro x hx
      have h := congrArg (fun v : (Space d) ↦ fderiv ℝ S.field x v) hue
      simp only [map_smul,hz x hx,smul_zero] at h
      simp [liftStep,h.symm,K]⟩
  obtain ⟨b,hb⟩ := (S.equations.mono hU).amplitude_constant isOpen_ball (convex_ball _ _).isPreconnected (S.smooth.mono hU)
  have hamp : amplitude (S.field p)=a := amplitude_eq_of_unit_max he ha.le (H.maximizes p hp) rfl
  have hm (x : (Space d)) (hx : x ∈ U) : S'.Maximizes x := by
    intro v hv
    change ⟪K (S.field x) v v,v⟫_ℝ ≤ sectionValue S.field (fun _ ↦ e) x
    rw [← directionProfile_apply,hval x hx,← hamp,hb p (mem_ball_self hs),← hb x hx]
    exact directionProfile_le_amplitude (by simp [mem_closedBall,dist_zero_right,hv]) _
  have hF (x : (Space d)) (hx : x ∈ U) : Nonempty (FixedAxis.SliceFrame (S.field x) u) := by
    have hh := S'.idempotent_frame hx (hm x hx)
    change Nonempty (FixedAxis.SliceFrame (S.field x) ((sectionValue S.field (fun _ ↦ e) x)⁻¹ • e)) at hh
    rwa [hval x hx] at hh
  refine ⟨p,hp,s,hs,hU,u,fun x hx ↦ ⟨hz x hx,?_⟩,?_⟩
  · exact FixedAxis.constant_slice isOpen_ball (S.smooth.mono hU) (S.equations.mono hU).quartic hId hz hF hx
  · intro hu
    exact hne' (by simpa [hu] using hue.symm)

end EuclideanMidpointRigidity

end
end



theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro scalar d S patch ne axis
  letI : EuclideanMidpointRigidity.ScalarJetAmplitude := scalar
  exact patch.nonzero_fixed_directions ne axis
