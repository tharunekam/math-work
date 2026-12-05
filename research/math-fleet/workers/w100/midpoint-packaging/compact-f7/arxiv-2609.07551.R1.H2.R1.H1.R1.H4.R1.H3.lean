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
open scoped InnerProductSpace Topology
namespace EuclideanMidpointRigidity

variable {d : ℕ}

private theorem K_zero_left' (c : (Cubic d)) (h : (Space d)) : K c 0 h = 0 := by simp [K]
private theorem K_zero_right' (c : (Cubic d)) (h : (Space d)) : K c h 0 = 0 := by simp [K]

theorem hasDerivAt_obstruction {c : ℝ → (Cubic d)} {j : ℝ → (Space d) →L[ℝ] (Cubic d)}
    {c' : (Cubic d)} {j' : (Space d) →L[ℝ] (Cubic d)} {t : ℝ}
    (hc : HasDerivAt c c' t) (hj : HasDerivAt j j' t) (h : (Space d)) :
    HasDerivAt (fun s ↦ obstruction (c s) (j s) h)
      (obstruction (c t) j' h + obstruction c' (j t) h) t := by
  have hh := hasDerivAt_const t h
  have hjh : HasDerivAt (fun s ↦ j s h) (j' h) t := by simpa using hj.clm_apply hh
  have hq : HasDerivAt (fun s ↦ K (c s) h h) (K c' h h) t := by
    simpa only [K_zero_left', K_zero_right', add_zero] using hasDerivAt_K hc hh hh
  have hu : HasDerivAt (fun s ↦ K (j s h) h h) (K (j' h) h h) t := by
    simpa only [K_zero_left', K_zero_right', add_zero] using hasDerivAt_K hjh hh hh
  have h₁ := (hasDerivAt_K hc hh hu).const_smul (2:ℝ)
  have h₂ := (hasDerivAt_K (hj.clm_apply hq) hh hh).const_smul (5:ℝ)
  have h₃ := (hasDerivAt_K hjh hh hq).const_smul (4:ℝ)
  have hv := (h₁.add h₂).sub h₃
  simp only [obstruction, ← Nat.cast_smul_eq_nsmul ℝ]
  convert! hv using 1
  simp only [K_zero_left', K_zero_right', K_add_coeff, add_zero]
  push_cast
  module

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in

theorem prolongation_of_quartic {Ω : Set (Space d)} {C : (Space d) → (Cubic d)}
    (hΩ : IsOpen Ω) (smooth : ContDiffOn ℝ 2 C Ω) (hm : QuarticOn Ω C)
    {p : (Space d)} (hp : p ∈ Ω) (l h : (Space d)) :
    obstruction (C p) ((fderiv ℝ (fderiv ℝ C) p) l) h +
      obstruction ((fderiv ℝ C p) l) (fderiv ℝ C p) h = 0 := by
  let line := fun s : ℝ ↦ p+s • l
  have hline : HasDerivAt line l 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add p
  have h₀ : line 0 = p := by simp [line]
  have hC := smooth.contDiffAt (hΩ.mem_nhds hp)
  have hJ : ContDiffAt ℝ 1 (fderiv ℝ C) p := hC.fderiv_right (by norm_num)
  have hc := (hC.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline h₀.symm
  have hj := (hJ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline h₀.symm
  have hd := hasDerivAt_obstruction hc hj h
  have hnear : ∀ᶠ s in 𝓝 (0:ℝ), line s ∈ Ω :=
    hline.continuousAt (h₀ ▸ hΩ.mem_nhds hp)
  have hz : HasDerivAt (fun s ↦ obstruction (C (line s)) (fderiv ℝ C (line s)) h) 0 0 :=
    (hasDerivAt_const 0 (0:(Space d))).congr_of_eventuallyEq
      (hnear.mono fun s hs ↦ hm hs h)
  simpa only [Function.comp_apply, h₀] using hd.unique hz

end EuclideanMidpointRigidity
end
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

theorem append (f : E → F) (xs ys : List E) : directions f (xs++ys)=directions (directions f ys) xs := by
  induction xs with
  | nil => rfl
  | cons w xs ih => simp only [List.cons_append,directions,ih]

theorem congr_germ {p : E} {f g : E → F} (h : f =ᶠ[𝓝 p] g) (xs : List E) :
    directions f xs =ᶠ[𝓝 p] directions g xs := by
  induction xs with
  | nil => exact h
  | cons w ws ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun _ he ↦ DFunLike.congr_fun he w

theorem smooth {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (xs : List E) :
    ContDiffOn ℝ ∞ (directions f xs) W := by
  induction xs with
  | nil => exact hf
  | cons w ws ih => exact (ih.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const

theorem linear_map {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (L : F →L[ℝ] G) (xs : List E) : EqOn (directions (L ∘ f) xs) (L ∘ directions f xs) W := by
  induction xs with
  | nil => exact fun _ _ ↦ rfl
  | cons w ws ih =>
    intro p hp
    have hn := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun _ h ↦ ih h
    have hd := L.hasFDerivAt.comp p (((smooth hW hf ws).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun ((Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hn).trans hd.fderiv) w

theorem add {W : Set E} {f g : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W)
    (xs : List E) : EqOn (directions (fun x ↦ f x+g x) xs) (fun x ↦ directions f xs x+directions g xs x) W := by
  induction xs with
  | nil => exact fun _ _ ↦ rfl
  | cons w ws ih =>
    intro p hp
    have hn := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun _ h ↦ ih h
    have df := (((smooth hW hf ws).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have dg := (((smooth hW hg ws).contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun ((Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hn).trans (df.fun_add dg).fderiv) w

theorem perm {W : Set E} {f : E → F} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {xs ys : List E} (h : xs.Perm ys) : EqOn (directions f xs) (directions f ys) W := by
  induction h with
  | nil => exact fun _ _ ↦ rfl
  | cons w h ih =>
    intro p hp
    have hn := (show ∀ᶠ q in 𝓝 p, q ∈ W from hW.mem_nhds hp).mono fun _ h ↦ ih h
    exact DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hn) w
  | swap a b xs =>
    intro p hp
    let g := directions f xs
    let H := fderiv ℝ (fderiv ℝ g) p
    have hg : ContDiffAt ℝ ∞ g p := (smooth hW hf xs).contDiffAt (hW.mem_nhds hp)
    have he (v w : E) : directional (directional g v) w p=H w v := by
      let L := ContinuousLinearMap.apply ℝ F v
      have hF := L.hasFDerivAt.comp p ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
      exact DFunLike.congr_fun hF.fderiv w
    change directional (directional g a) b p=directional (directional g b) a p
    rw [he,he]; exact (hg.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField, ← WithTop.coe_ofNat (α := ℕ∞) 2]; exact WithTop.coe_le_coe.mpr le_top)) b a
  | trans h₁ h₂ ih₁ ih₂ => exact fun x hx ↦ (ih₁ hx).trans (ih₂ hx)

theorem zero (xs : List E) : directions (fun _ : E ↦ (0:F)) xs=fun _ ↦ 0 := by
  induction xs with
  | nil => rfl
  | cons w ws ih => funext p; simp [directions,ih,directional]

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

theorem leading_apply {W : Set E} (hW : IsOpen W) {p : E} (hp : p ∈ W)
    (xs : List E) {A : E → F →L[ℝ] G} {v : E → F} (hA : ContDiffOn ℝ ∞ A W) (hv : ContDiffOn ℝ ∞ v W)
    (hzero : ∀ ys : List E, ys.length< xs.length → directions A ys p=0) :
    directions (fun x ↦ A x (v x)) xs p=directions A xs p (v p) := by
  induction xs using List.reverseRecOn generalizing A v with
  | nil => rfl
  | append_singleton xs w ih =>
    let A' := directional A w
    let v' := directional v w
    have hsA : ContDiffOn ℝ ∞ A' W := smooth hW hA [w]
    have hsv : ContDiffOn ℝ ∞ v' W := smooth hW hv [w]
    have he : directional (fun x ↦ A x (v x)) w =ᶠ[𝓝 p] (fun x ↦ A' x (v x)+A x (v' x)) :=
      (show ∀ᶠ x in 𝓝 p, x ∈ W from hW.mem_nhds hp).mono fun x hx ↦
        directional_apply ((hA.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
          ((hv.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) w
    have hA' (ys : List E) (hy : ys.length< xs.length) : directions A' ys p=0 := by
      change directions (directions A [w]) ys p=0
      rw [← append]
      exact hzero _ (by simpa using hy)
    have hlow (ys : List E) (hy : ys.length≤ xs.length) : directions A ys p=0 :=
      hzero ys (by simpa using Nat.lt_succ_of_le hy)
    rw [append,append]
    change directions (directional (fun x ↦ A x (v x)) w) xs p=directions A' xs p (v p)
    rw [(congr_germ he xs).eq_of_nhds,add hW (hsA.clm_apply hv) (hA.clm_apply hsv) xs hp]
    dsimp only
    rw [ih hsA hv hA',ih hA hsv (fun ys hy ↦ hlow ys hy.le),hlow xs le_rfl,zero_apply,add_zero]

end EuclideanMidpointRigidity.directions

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
open Set Metric Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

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
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

namespace OrientedEndpointChart
variable {C : Space d → Cubic d} {p : Space d} (D : OrientedEndpointChart C p)

end OrientedEndpointChart
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Horizontal
variable {d : ℕ}

end EuclideanMidpointRigidity.Horizontal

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

end EuclideanMidpointRigidity.Horizontal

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

end EuclideanMidpointRigidity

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

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)
include H

end HorizontalPatch
end EuclideanMidpointRigidity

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
namespace EuclideanMidpointRigidity.FixedAxis
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def mixedWeight (a b c d x y z : ℝ) :=
  (4*d+20*a-8*b-8*c)*x+(4*d+20*b-8*c-8*a)*y+(4*d+20*c-8*a-8*b)*z

set_option maxHeartbeats 1600000 in
theorem polar_weight (A : RealTrilinear E) (B : E →ₗ[ℝ] E) (d : ℝ)
    (hs : ∀ l i j, A l i j=A l j i)
    (h : ∀ v, 2*d*A v v v+10*A (B v) v v-8*A v v (B v)=0)
    {x y z : E} {a b c : ℝ} (hx : B x=a • x) (hy : B y=b • y) (hz : B z=c • z) :
    mixedWeight a b c d (A x y z) (A y x z) (A z x y)=0 := by
  let f := fun v ↦ 2*d*A v v v+10*A (B v) v v-8*A v v (B v)
  have he : mixedWeight a b c d (A x y z) (A y x z) (A z x y)=
      f (x+y+z)-f (x+y)-f (x+z)-f (y+z)+f x+f y+f z := by
    simp only [f,mixedWeight,map_add,LinearMap.add_apply,add_apply,hx,hy,hz,
      map_smul,LinearMap.smul_apply,smul_apply,smul_eq_mul,hs]
    ring
  simpa only [f,h,sub_self,add_zero] using he

private theorem single_weight {a b c d x y z w : ℝ}
    (h : mixedWeight a b c d x y z=0) (hW : a*x+b*y+c*z+d*w=0)
    (hL : a+b+c+d=0) (hz : d=0 → w=0) :
    10*w=if d=0 then 0 else 3*(x+y+z+w) := by
  split_ifs with hd
  · rw [hz hd,mul_zero]
  · have eqn : d*(10*w-3*(x+y+z+w))=0 := by
      dsimp only [mixedWeight] at h
      linear_combination (-h+28*hW-8*(x+y+z)*hL)/4
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left hd)

theorem four_weights {a b c d x y z w : ℝ}
    (h₁ : mixedWeight a b c d x y z=0) (h₂ : mixedWeight b c d a y z w=0)
    (h₃ : mixedWeight c d a b z w x=0) (h₄ : mixedWeight d a b c w x y=0)
    (hW : a*x+b*y+c*z+d*w=0)
    (hx : a=0 → x=0) (hy : b=0 → y=0) (hz : c=0 → z=0) (hw : d=0 → w=0) :
    x+y+z+w=0 := by
  by_contra hs
  have hprod : (a+b+c+d)*(x+y+z+w)=0 := by
    dsimp only [mixedWeight] at h₁ h₂ h₃ h₄
    linear_combination 6*hW-(h₁+h₂+h₃+h₄)/12
  have hL := (mul_eq_zero.mp hprod).resolve_right hs
  have e₁ := single_weight h₁ hW hL hw
  have e₂ := single_weight h₂ (by linarith only [hW]) (by linarith only [hL]) hx
  have e₃ := single_weight h₃ (by linarith only [hW]) (by linarith only [hL]) hy
  have e₄ := single_weight h₄ (by linarith only [hW]) (by linarith only [hL]) hz
  apply hs
  split_ifs at e₁ e₂ e₃ e₄ <;> linarith only [e₁,e₂,e₃,e₄]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

theorem factor_rows {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0) (y o : (Space d)) :
    let B := K c u
    ⟪K (J y) y y,B y⟫_ℝ =0 ∧
    2*⟪K (J y) y y,B o⟫_ℝ +10*jetEntry J (B y) y y o-8*jetEntry J y y (B y) o=0 := by
  have hlast (l x z : (Space d)) : ⟪K (J l) x z,u⟫_ℝ =0 := by rw [inner_slot,hJ,inner_zero_left]
  have hK (x z : (Space d)) : K (0:(Cubic d)) x z=0 := rfl
  have hzero (x : (Space d)) : K c x 0=0 := map_zero _
  have hscalar := congrArg (fun z : (Space d) ↦ ⟪z,u⟫_ℝ) (hQ y)
  simp only [obstruction,inner_add_left,inner_sub_left,← Nat.cast_smul_eq_nsmul ℝ,real_inner_smul_left,
    inner_zero_left,hlast,K_selfAdjoint c y _ u,K_symm c y u] at hscalar
  have hv := row31_zero hQ o y u
  simp only [row31,term,hu,hK,K_symm (J _) y u,hJ,hzero,K_symm c y u,K_selfAdjoint c u _ o,
    inner_zero_left,mul_zero,zero_add,add_zero,sub_zero] at hv
  dsimp only [jetEntry,cubicEntry]
  constructor
  · norm_num at hscalar
    linarith only [hscalar]
  · linarith only [hv]

theorem weighted_killing {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0) (y : (Space d)) :
    directionProfile y (J (K c u y))=0 := by
  obtain ⟨h₁,h₂⟩ := factor_rows hQ hu hJ y y
  rw [jetEntry_swap₂ J y y (K c u y) y] at h₂
  dsimp only [jetEntry,cubicEntry] at h₂
  rw [directionProfile_apply]
  linarith only [h₁,h₂]

theorem weighted_row {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u o : (Space d)} {b : ℝ}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0)
    (ho : K c u o=b • o) (y : (Space d)) :
    let A := entryForm J o
    let B := K c u
    2*b*A y y y+10*A (B y) y y-8*A y y (B y)=0 := by
  have hh := (factor_rows hQ hu hJ y o).2
  rw [ho,real_inner_smul_right,inner_slot,jetEntry_swap₂ J (K c u y) y y o,
    jetEntry_swap₁ J (K c u y) y o y,jetEntry_swap₂ J y y (K c u y) o,jetEntry_swap₁ J y y o (K c u y)] at hh
  change 2*b*entry J o y y y+10*entry J o (K c u y) y y-8*entry J o y y (K c u y)=0
  dsimp only [entry,jetEntry,cubicEntry] at hh ⊢
  linarith only [hh]

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem polarize_killing_jet {J : (Space d) →L[ℝ] (Cubic d)} (he : ∀ v, directionProfile v (J v)=0) (h l : (Space d)) :
    directionProfile h (J l)+3*⟪l,K (J h) h h⟫_ℝ =0 := by
  let v := fun t : ℝ ↦ h+t • l
  have hv : HasDerivAt v l 0 := by simpa only [v,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const l).const_add h
  have h₀ : v 0=h := by simp [v]
  have hd := Horizontal.hasDerivAt_profile (J.hasFDerivAt.comp_hasDerivAt 0 hv) hv
  have hz : HasDerivAt (fun t ↦ directionProfile (v t) (J (v t))) 0 0 :=
    (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ he (v t))
  simpa only [Function.comp_apply,h₀] using hd.unique hz

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.Quartic
variable {d : ℕ}

def symJet (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :=
  jetEntry J w x y z+jetEntry J x w y z+jetEntry J y w x z+jetEntry J z w x y

private theorem rotate (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) : symJet J w x y z=symJet J x y z w := by
  simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

private theorem add_first (J : (Space d) →L[ℝ] (Cubic d)) (a b x y z : (Space d)) :
    symJet J (a+b) x y z=symJet J a x y z+symJet J b x y z := by
  simp only [symJet,jetEntry,cubicEntry,map_add,K_add_coeff,K_add_left,inner_add_left]; ring

private theorem smul_first (J : (Space d) →L[ℝ] (Cubic d)) (r : ℝ) (a x y z : (Space d)) :
    symJet J (r • a) x y z=r*symJet J a x y z := by
  simp only [symJet,jetEntry,cubicEntry,map_smul,K_smul_coeff,K_smul_left,real_inner_smul_left]; ring

private theorem add_second (J : (Space d) →L[ℝ] (Cubic d)) (w a b y z : (Space d)) :
    symJet J w (a+b) y z=symJet J w a y z+symJet J w b y z := by
  rw [rotate,add_first,← rotate J w a y z,← rotate J w b y z]

private theorem add_third (J : (Space d) →L[ℝ] (Cubic d)) (w x a b z : (Space d)) :
    symJet J w x (a+b) z=symJet J w x a z+symJet J w x b z := by
  rw [rotate,add_second,← rotate J w x a z,← rotate J w x b z]

private theorem add_last (J : (Space d) →L[ℝ] (Cubic d)) (w x y a b : (Space d)) :
    symJet J w x y (a+b)=symJet J w x y a+symJet J w x y b := by
  rw [rotate,add_third,← rotate J w x y a,← rotate J w x y b]

private theorem swap_middle (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :
    symJet J w x y z=symJet J w y x z := by simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

private theorem swap_last (J : (Space d) →L[ℝ] (Cubic d)) (w x y z : (Space d)) :
    symJet J w x y z=symJet J w x z y := by simp only [symJet,jetEntry_swap₁,jetEntry_swap₂]; ring

theorem symJet_of_killing {J : (Space d) →L[ℝ] (Cubic d)} (h : ∀ v, directionProfile v (J v)=0) (w x y z : (Space d)) :
    symJet J w x y z=0 := by
  have diag (v : (Space d)) : symJet J w v v v=0 := by
    have hh := polarize_killing_jet h v w
    have hslot : ⟪w,K (J v) v v⟫_ℝ =jetEntry J v w v v := by
      exact (real_inner_comm _ _).trans ((jetEntry_swap₂ J v v v w).trans (jetEntry_swap₁ J v v w v))
    rw [directionProfile_apply,hslot] at hh
    dsimp only [symJet,jetEntry,cubicEntry] at hh ⊢
    linarith only [hh]
  have e := diag (x+y+z)
  have exy := diag (x+y)
  have exz := diag (x+z)
  have eyz := diag (y+z)
  simp only [add_second,add_third,add_last,swap_middle,swap_last] at e exy exz eyz ⊢
  linarith only [e,exy,exz,eyz,diag x,diag y,diag z]

theorem killing_of_symJet_basis {ι : Type*} (B : Module.Basis ι ℝ (Space d)) {J : (Space d) →L[ℝ] (Cubic d)}
    (h : ∀ i j k l, symJet J (B i) (B j) (B k) (B l)=0) (v : (Space d)) :
    directionProfile v (J v)=0 := by
  have extend (x y z : (Space d)) (hh : ∀ i, symJet J (B i) x y z=0) (w : (Space d)) : symJet J w x y z=0 := by
    let L : (Space d) →ₗ[ℝ] ℝ := ⟨⟨fun q ↦ symJet J q x y z,fun a b ↦ add_first _ _ _ _ _ _⟩,fun r a ↦ smul_first _ _ _ _ _ _⟩
    have hL : L=0 := B.ext hh
    exact DFunLike.congr_fun hL w
  have mixed (w x y z : (Space d)) : symJet J w x y z=0 := by
    apply extend
    intro i
    rw [rotate]
    apply extend
    intro j
    rw [rotate]
    apply extend
    intro k
    rw [rotate]
    exact extend _ _ _ (fun l ↦ h l i j k) _
  have hz := mixed v v v v
  rw [directionProfile_apply]
  dsimp only [symJet,jetEntry,cubicEntry] at hz
  linarith only [hz]

end EuclideanMidpointRigidity.Quartic

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

theorem eigen_mixed {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u x y z w : (Space d)} {a b s t : ℝ}
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0)
    (hx : K c u x=a • x) (hy : K c u y=b • y) (hz : K c u z=s • z) (hw : K c u w=t • w) :
    mixedWeight a b s t (jetEntry J x y z w) (jetEntry J y x z w) (jetEntry J z x y w)=0 := by
  have h := polar_weight (entryForm J w) (c.val u).toLinearMap t (entry_swap J w)
    (weighted_row hQ hu hJ hw) hx hy hz
  change mixedWeight a b s t (jetEntry J x w y z) (jetEntry J y w x z) (jetEntry J z w x y)=0 at h
  simpa only [jetEntry_swap₁,jetEntry_swap₂] using h

theorem killing_of_slice_kernel {c : (Cubic d)} {J : (Space d) →L[ℝ] (Cubic d)} {u : (Space d)} (F : SliceFrame c u)
    (hQ : ∀ v, obstruction c J v=0) (hu : J u=0) (hJ : ∀ l v, K (J l) u v=0)
    (hk : ∀ l, K c u l=0 → J l=0) (v : (Space d)) : directionProfile v (J v)=0 := by
  apply killing_of_symJet_basis F.basis.toBasis _ v
  intro i j k l
  let x := F.basis i
  let y := F.basis j
  let z := F.basis k
  let w := F.basis l
  let a := F.eigenvalue i
  let b := F.eigenvalue j
  let s := F.eigenvalue k
  let t := F.eigenvalue l
  have hx : K c u x=a • x := F.eigen i
  have hy : K c u y=b • y := F.eigen j
  have hz : K c u z=s • z := F.eigen k
  have hw : K c u w=t • w := F.eigen l
  have he := symJet_of_killing (J := J.comp (c.val u)) (weighted_killing hQ hu hJ) x y z w
  have eigen_zero {q : ℝ} {n : (Space d)} (hn : K c u n=q • n) (hq : q=0) (i j k : (Space d)) :
      jetEntry J n i j k=0 := by
    have h₀ := hk n (by simpa only [hq,zero_smul] using hn)
    simp [jetEntry,cubicEntry,h₀,K]
  change jetEntry J x y z w+jetEntry J y x z w+jetEntry J z x y w+jetEntry J w x y z=0
  apply four_weights (a := a) (b := b) (c := s) (d := t)
  · exact eigen_mixed hQ hu hJ hx hy hz hw
  · simpa only [jetEntry_swap₁,jetEntry_swap₂] using eigen_mixed hQ hu hJ hy hz hw hx
  · simpa only [jetEntry_swap₁,jetEntry_swap₂] using eigen_mixed hQ hu hJ hz hw hx hy
  · simpa only [jetEntry_swap₁,jetEntry_swap₂] using eigen_mixed hQ hu hJ hw hx hy hz
  · change jetEntry J (K c u x) y z w+jetEntry J (K c u y) x z w+
      jetEntry J (K c u z) x y w+jetEntry J (K c u w) x y z=0 at he
    rw [hx,hy,hz,hw] at he
    simpa only [jetEntry,cubicEntry,map_smul,K_smul_coeff,real_inner_smul_left] using he
  · exact fun h ↦ eigen_zero hx h _ _ _
  · exact fun h ↦ eigen_zero hy h _ _ _
  · exact fun h ↦ eigen_zero hz h _ _ _
  · exact fun h ↦ eigen_zero hw h _ _ _

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis
open Quartic
variable {d : ℕ}

def Resonant (b : ℝ) := b= -1/2 ∨ b=1/5

structure FrozenPair (c : Cubic d) (u : Space d) where
  jet : (Space d) → (Space d) →L[ℝ] (Cubic d)
  exchange : ∀ a l, jet a l=jet l a
  quartic : ∀ a v, obstruction c (jet a) v=0
  doubleAxis : ∀ a l, K (jet a l) u u=0
  support : ∀ {l : (Space d)} {b : ℝ}, K c u l=b • l → ¬ Resonant b → ∀ a, jet a l=0

namespace FrozenPair
variable {c : Cubic d} {u : Space d} (P : FrozenPair (d := d) c u)

def axial (a l x y : (Space d)) := entry (P.jet a) u l x y

theorem swap_source (a l x y : (Space d)) : P.axial a l x y=P.axial l a x y := by
  unfold axial entry; rw [P.exchange a l]

theorem swap_target (a l x y : (Space d)) : P.axial a l x y=P.axial a l y x := entry_swap _ _ _ _ _

theorem axis_zero (hu : K c u u=u) (a : (Space d)) : P.jet a u=0 :=
  P.support (b := 1) (by simpa only [one_smul] using hu) (by norm_num [Resonant]) a

private theorem axis_sum (F : SliceFrame c u) (hu : K c u u=u) (a x y z : (Space d)) :
    P.axial a x y z+P.axial a y x z+P.axial a z x y=0 := by
  let A := entryForm (P.jet a) u
  have h (v : (Space d)) : A v v v=0 := (diagonal_identities F (P.quartic a) hu (P.doubleAxis a) (P.axis_zero hu a) v).1
  have hs (i j k : (Space d)) : A i j k=A i k j := entry_swap _ _ _ _ _
  have h₁ := h (x+y+z)
  have h₂ := h (x+y)
  have h₃ := h (x+z)
  have h₄ := h (y+z)
  change A x y z+A y x z+A z x y=0
  simp only [map_add,LinearMap.add_apply,hs] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄,h x,h y,h z]

theorem opposite (F : SliceFrame c u) (hu : K c u u=u) (a b i j : (Space d)) :
    P.axial a b i j=P.axial i j a b := by
  have h₁ := P.axis_sum F hu a b i j
  have h₂ := P.axis_sum F hu b a i j
  have h₃ := P.axis_sum F hu i j a b
  have h₄ := P.axis_sum F hu j i a b
  simp only [swap_source,swap_target] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

private theorem eigen_pair (hu : K c u u=u) (l : (Space d)) {x y z : (Space d)} {a b s : ℝ}
    (hx : K c u x=a • x) (hy : K c u y=b • y) (hz : K c u z=s • z) :
    (4*s+20*a-8*b-4)*P.axial l x y z+(4*s+20*b-8*a-4)*P.axial l y x z=0 := by
  let J := P.jet l
  have h := row211_zero (P.quartic l) z u x y
  have ht (v : (Space d)) : ⟪K c u v,z⟫_ℝ =s*⟪v,z⟫_ℝ := by rw [K_selfAdjoint,hz,real_inner_smul_right]
  have hK (x y : (Space d)) : K (0:(Cubic d)) x y=0 := rfl
  have h₀ (w : (Space d)) : K c w 0=0 := map_zero _
  simp only [row211,term,K_symm c x u,K_symm c y u,hu,hx,hy,ht,map_smul,K_smul_coeff,K_smul_right,
    P.axis_zero hu,P.doubleAxis,hK,h₀,K_symm (P.jet l x) y u,K_symm (P.jet l y) x u,
    inner_zero_left,real_inner_smul_left,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at h
  dsimp only [axial,entry]
  linarith only [h]

theorem axial_eigen_zero (F : SliceFrame c u) (hu : K c u u=u) (l : (Space d))
    {x y z : (Space d)} {a b s : ℝ} (hx : K c u x=a • x) (hy : K c u y=b • y) (hz : K c u z=s • z) :
    P.axial l x y z=0 := by
  by_cases ha : Resonant a
  · by_cases hb : Resonant b
    · by_cases ht : Resonant s
      · have h₁ := P.eigen_pair hu l hx hy hz
        have h₂ := P.eigen_pair hu l hy hz hx
        have h₃ := P.eigen_pair hu l hz hx hy
        rw [P.swap_target l y z x,P.swap_target l z y x] at h₂
        rw [P.swap_target l x z y] at h₃
        rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases ht with ht|ht <;>
          rw [ha,hb,ht] at h₁ h₂ h₃ <;> linarith only [h₁,h₂,h₃]
      · rw [P.opposite F hu]
        simp [axial,entry,P.support hz ht,K]
    · rw [P.opposite F hu,P.swap_source y z]
      simp [axial,entry,P.support hy hb,K]
  · simp [axial,entry,P.support hx ha,K]

theorem axial_zero (F : SliceFrame c u) (hu : K c u u=u) (l a x : (Space d)) : K (P.jet l a) u x=0 := by
  let A := entryForm (P.jet l) u
  have h : A=0 := by
    apply F.basis.toBasis.ext; intro i
    apply F.basis.toBasis.ext; intro j
    apply F.basis.toBasis.ext; intro k
    exact P.axial_eigen_zero F hu l (F.eigen i) (F.eigen j) (F.eigen k)
  apply ext_inner_right ℝ
  intro y
  rw [inner_zero_left]
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h a) x) y

end FrozenPair
end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem directions.two {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : Set X} {f : X → Y} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {p : X} (hp : p ∈ W) (w v : X) (xs : List X) :
    directions f (w::v::xs) p=fderiv ℝ (fderiv ℝ (directions f xs)) p w v := by
  let L := ContinuousLinearMap.apply ℝ Y v
  have hg := (directions.smooth hW hf xs).contDiffAt (hW.mem_nhds hp)
  have hd := L.hasFDerivAt.comp p ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv w

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)

private theorem smooth_transport (S : LiftedSection d) (w : (Space d)) :
    ContDiffOn ℝ ∞ (fun q ↦ Horizontal.transport (S.field q) (S.axis q) (S.a q) w) S.domain := by
  let L : (Cubic d) →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hK {v : (Space d) → (Space d)} (hv : ContDiffOn ℝ ∞ v S.domain) :
      ContDiffOn ℝ ∞ (fun q ↦ K (S.field q) (S.axis q) (v q)) S.domain :=
    by
      have hi := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) («E» := (Cubic d)) (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) L
      have hs := ContDiff.comp_contDiffOn («E» := (Space d)) (F := (Cubic d)) (G := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) hi S.smooth
      exact (hs.clm_apply S.smoothAxis).clm_apply hv
  have ha : ContDiffOn ℝ ∞ S.a S.domain := contDiffOn_sectionValue S.smooth S.smoothAxis
  have hv : ContDiffOn ℝ ∞ (fun q ↦ Horizontal.doubleShift (S.field q) (S.axis q) (S.a q) w) S.domain :=
    ((contDiffOn_const (c := (2:ℝ))).smul (hK contDiffOn_const)).add (ha.smul contDiffOn_const)
  exact ((contDiffOn_const (c := (10:ℝ))).smul (hK hv)).sub (((contDiffOn_const (c := (2:ℝ))).mul ha).smul hv)

private theorem differentiated_slope {S : LiftedSection d} (J : (Space d) →L[ℝ] (Cubic d)) (xs : List (Space d)) {p : (Space d)}
    (hp : p ∈ S.domain) (v : (Space d)) :
    directions (fun y ↦ J.comp (fderiv ℝ S.axis y)) xs p v=J (directions S.axis (xs++[v]) p) := by
  let A := fun y ↦ J.comp (fderiv ℝ S.axis y)
  have hA : ContDiffOn ℝ ∞ A S.domain := contDiffOn_const.clm_comp (S.smoothAxis.fderiv_of_isOpen S.isOpen (by simp))
  let L := ContinuousLinearMap.apply ℝ (Cubic d) v
  have h₁ := directions.linear_map S.isOpen hA L xs hp
  have h₂ := directions.linear_map S.isOpen (directions.smooth S.isOpen S.smoothAxis [v]) J xs hp
  rw [directions.append]
  exact h₁.symm.trans h₂

include H in
theorem osculating_support {p : (Space d)} (hp : p ∈ S.domain) (xs : List (Space d))
    (hI : InactiveThrough S xs.length) {v : (Space d)} {b : ℝ}
    (he : K (S.field p) (S.idempotent p) v=b • v) (hn : ¬ FixedAxis.Resonant b) :
    fderiv ℝ S.field p (directions S.axis (xs++[v]) p)=0 := by
  let J := fderiv ℝ S.field p
  let A := fun y ↦ J.comp (fderiv ℝ S.axis y)
  let V := fun y ↦ Horizontal.transport (S.field y) (S.axis y) (S.a y) v
  have hA : ContDiffOn ℝ ∞ A S.domain := contDiffOn_const.clm_comp (S.smoothAxis.fderiv_of_isOpen S.isOpen (by simp))
  have hl (ys : List (Space d)) (hy : ys.length< xs.length) : directions A ys p=0 := by
    ext w : 1
    rw [differentiated_slope J ys hp w]
    exact hI _ (by simpa using hy) p hp
  have hz : (fun y ↦ A y (V y)) =ᶠ[𝓝 p] (fun _ ↦ 0) :=
    (show ∀ᶠ y in 𝓝 p, y ∈ S.domain from S.isOpen.mem_nhds hp).mono fun y hy ↦ by
      change J (fderiv ℝ S.axis y (V y))=0
      rw [show fderiv ℝ S.axis y (V y)=0 from H.horizontal y hy v,map_zero]
  have hh := directions.leading_apply S.isOpen hp xs hA (smooth_transport S v) hl
  rw [(directions.congr_germ hz xs).eq_of_nhds,directions.zero] at hh
  have ha : 0< S.a p := S.positive p hp
  have he' : K (S.field p) (S.axis p) v=(S.a p*b) • v := by
    rw [LiftedSection.idempotent,K_smul_left] at he
    have h := congrArg (fun z : (Space d) ↦ S.a p • z) he
    simpa only [smul_smul,mul_inv_cancel₀ ha.ne',one_smul] using h
  have hs : (2*(S.a p*b)+S.a p)*(10*(S.a p*b)-2*S.a p)≠0 := by
    have hb₁ : 2*b+1≠0 := fun h ↦ hn (Or.inl (by linarith))
    have hb₂ : 10*b-2≠0 := fun h ↦ hn (Or.inr (by linarith))
    have h := mul_ne_zero (mul_ne_zero ha.ne' hb₁) (mul_ne_zero ha.ne' hb₂)
    convert h using 1 <;> ring
  change 0=directions A xs p (Horizontal.transport (S.field p) (S.axis p) (S.a p) v) at hh
  rw [Horizontal.transport_eigen he',map_smul] at hh
  exact (differentiated_slope J xs hp v).symm.trans ((smul_eq_zero.mp hh.symm).resolve_left hs)

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.FixedAxis.FrozenPair
open Quartic
variable {d : ℕ} {c : Cubic d} {u : Space d} (P : FrozenPair (d := d) c u)

def component (a l x y z : (Space d)) := jetEntry (P.jet a) l x y z

theorem swap_pair (a l x y z : (Space d)) : P.component a l x y z=P.component l a x y z := by
  dsimp only [component,jetEntry]; rw [P.exchange a l]

theorem swap_inner₁ (a l x y z : (Space d)) : P.component a l x y z=P.component a l y x z := jetEntry_swap₁ _ _ _ _ _
theorem swap_inner₂ (a l x y z : (Space d)) : P.component a l x y z=P.component a l x z y := jetEntry_swap₂ _ _ _ _ _

theorem killing (F : SliceFrame c u) (hu : K c u u=u) (l w : (Space d)) : directionProfile w (P.jet l w)=0 :=
  killing_of_slice_kernel F (P.quartic l) (P.axis_zero hu l) (P.axial_zero F hu l)
    (fun x hx ↦ P.support (b := 0) (by simpa only [zero_smul] using hx) (by norm_num [Resonant]) l) w

theorem vertex_sum (F : SliceFrame c u) (hu : K c u u=u) (l x y z w : (Space d)) :
    P.component l x y z w+P.component l y x z w+P.component l z x y w+P.component l w x y z=0 :=
  symJet_of_killing (P.killing F hu l) x y z w

private theorem source_weight (F : SliceFrame c u) (hu : K c u u=u) (l : (Space d))
    {x y z w : (Space d)} {a b s t : ℝ}
    (hx : K c u x=a • x) (hy : K c u y=b • y) (hz : K c u z=s • z) (hw : K c u w=t • w)
    (hn : P.component l x y z w≠0) : a+b+s+t=5*a := by
  let X := P.component l x y z w
  let Y := P.component l y x z w
  let Z := P.component l z x y w
  let V := P.component l w x y z
  have h₀ : X+Y+Z+V=0 := P.vertex_sum F hu l x y z w
  have hW : a*X+b*Y+s*Z+t*V=0 := by
    have h := symJet_of_killing (J := (P.jet l).comp (c.val u))
      (weighted_killing (P.quartic l) (P.axis_zero hu l) (P.axial_zero F hu l)) x y z w
    change jetEntry (P.jet l) (K c u x) y z w+jetEntry (P.jet l) (K c u y) x z w+
      jetEntry (P.jet l) (K c u z) x y w+jetEntry (P.jet l) (K c u w) x y z=0 at h
    rw [hx,hy,hz,hw] at h
    simpa only [X,Y,Z,V,component,jetEntry,cubicEntry,map_smul,K_smul_coeff,real_inner_smul_left] using h
  have hr : mixedWeight b s t a Y Z V=0 := by
    simpa only [Y,Z,V,component,jetEntry_swap₁,jetEntry_swap₂] using
      eigen_mixed (P.quartic l) (P.axis_zero hu l) (P.axial_zero F hu l) hy hz hw hx
  have hprod : (a+b+s+t-5*a)*X=0 := by
    dsimp only [mixedWeight] at hr
    linear_combination (hr-(12*a-8*(a+b+s+t))*h₀-28*hW)/8
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hn)

theorem pair_weights (F : SliceFrame c u) (hu : K c u u=u)
    {l x y z w : (Space d)} {a b s t h : ℝ}
    (hl : K c u l=a • l) (hx : K c u x=b • x) (hy : K c u y=s • y) (hz : K c u z=t • z) (hw : K c u w=h • w)
    (hn : P.component l x y z w≠0) : Resonant b ∧ a=b ∧ s+t+h=4*b := by
  have ht := P.source_weight F hu l hx hy hz hw hn
  have ht' := P.source_weight F hu x hl hy hz hw (by rwa [P.swap_pair x l])
  have hb : Resonant b := by
    by_contra hh
    exact hn (by simp [component,jetEntry,cubicEntry,P.support hx hh,K])
  exact ⟨hb,by linarith only [ht,ht'],by linarith only [ht]⟩

end EuclideanMidpointRigidity.FixedAxis.FrozenPair

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.FixedAxis.FrozenPair
variable {d : ℕ} {c : Cubic d} {u : Space d} (P : FrozenPair (d := d) c u)

private theorem different_sources (F : SliceFrame c u) (hu : K c u u=u)
    {l x y z w : (Space d)} {a b s t h : ℝ}
    (hl : K c u l=a • l) (hx : K c u x=b • x) (hy : K c u y=s • y) (hz : K c u z=t • z) (hw : K c u w=h • w)
    (hab : a≠b) : P.component l x y z w=0 := by
  by_contra hn
  exact hab (P.pair_weights F hu hl hx hy hz hw hn).2.1

private theorem two_different_targets (F : SliceFrame c u) (hu : K c u u=u)
    {l x y z w : (Space d)} {b s t h : ℝ}
    (hl : K c u l=b • l) (hx : K c u x=b • x) (hy : K c u y=s • y) (hz : K c u z=t • z) (hw : K c u w=h • w)
    (hzt : b≠t) (hwt : b≠h) : P.component l x y z w=0 := by
  have h₁ := P.vertex_sum F hu l x y z w
  rw [P.different_sources F hu hl hz hx hy hw hzt,P.different_sources F hu hl hw hx hy hz hwt,add_zero,add_zero] at h₁
  by_cases hs : b=s
  · subst s
    have h₂ := P.vertex_sum F hu x l y z w
    have h₃ := P.vertex_sum F hu y l x z w
    rw [P.different_sources F hu hx hz hl hy hw hzt,P.different_sources F hu hx hw hl hy hz hwt,
      add_zero,add_zero,P.swap_pair x l] at h₂
    rw [P.different_sources F hu hy hz hl hx hw hzt,P.different_sources F hu hy hw hl hx hz hwt,
      add_zero,add_zero,P.swap_pair y l,P.swap_pair y x] at h₃
    linarith only [h₁,h₂,h₃]
  · simpa only [P.different_sources F hu hl hy hx hz hw hs,add_zero] using h₁

theorem classification (F : SliceFrame c u) (hu : K c u u=u)
    {l x y z w : (Space d)} {a b s t h : ℝ}
    (hl : K c u l=a • l) (hx : K c u x=b • x) (hy : K c u y=s • y) (hz : K c u z=t • z) (hw : K c u w=h • w)
    (hn : P.component l x y z w≠0) :
    Resonant b ∧ a=b ∧ ((s=b ∧ t=b ∧ h=2*b) ∨ (s=b ∧ h=b ∧ t=2*b) ∨ (t=b ∧ h=b ∧ s=2*b)) := by
  obtain ⟨hr,rfl,hsum⟩ := P.pair_weights F hu hl hx hy hz hw hn
  refine ⟨hr,rfl,?_⟩
  by_cases hs : s=a
  · by_cases ht : t=a
    · exact Or.inl ⟨hs,ht,by linarith only [hs,ht,hsum]⟩
    · by_cases hh : h=a
      · exact Or.inr (Or.inl ⟨hs,hh,by linarith only [hs,hh,hsum]⟩)
      · exact False.elim (hn (P.two_different_targets F hu hl hx hy hz hw (Ne.symm ht) (Ne.symm hh)))
  · by_cases ht : t=a
    · by_cases hh : h=a
      · exact Or.inr (Or.inr ⟨ht,hh,by linarith only [ht,hh,hsum]⟩)
      · have h₀ := P.two_different_targets F hu hl hx hz hy hw (Ne.symm hs) (Ne.symm hh)
        exact False.elim (hn ((P.swap_inner₁ l x y z w).trans h₀))
    · have h₀ := P.two_different_targets F hu hl hx hw hy hz (Ne.symm hs) (Ne.symm ht)
      exact False.elim (hn (((P.swap_inner₂ l x y z w).trans (P.swap_inner₁ l x y w z)).trans h₀))

end EuclideanMidpointRigidity.FixedAxis.FrozenPair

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

theorem inactive_quartic {W : Set (Space d)} {C : (Space d) → (Cubic d)} {b : (Space d) → (Space d)} (hW : IsOpen W)
    (hC : ContDiffOn ℝ ∞ C W) (hb : ContDiffOn ℝ ∞ b W) (hQ : QuarticOn W C)
    (hI : ∀ q ∈ W, fderiv ℝ C q (b q)=0) {p : (Space d)} (hp : p ∈ W) (v : (Space d)) :
    obstruction (C p) ((fderiv ℝ C p).comp (fderiv ℝ b p)) v=0 := by
  have hh := prolongation_of_quartic hW (hC.of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)) hQ hp (b p) v
  rw [inactive_exchange hW hC hb hI hp,hI p hp] at hh
  have hz (J : (Space d) →L[ℝ] (Cubic d)) : obstruction (0:(Cubic d)) J v=0 := by simp [obstruction,K]
  have hn (J : (Space d) →L[ℝ] (Cubic d)) : obstruction (C p) (-J) v= -obstruction (C p) J v := by
    simp only [obstruction,neg_apply,K_neg_coeff,K_neg_right]; module
  simpa only [hz,hn,add_zero,neg_eq_zero] using hh

namespace HorizontalPatch
variable {S : LiftedSection d} (H : HorizontalPatch S)

def higherJet (S : LiftedSection d) (p : (Space d)) (xs : List (Space d)) (a : (Space d)) : (Space d) →L[ℝ] (Cubic d) :=
  (fderiv ℝ S.field p).comp (fderiv ℝ (fderiv ℝ (directions S.axis xs)) p a)

theorem higherJet_apply {p : (Space d)} (hp : p ∈ S.domain) (xs : List (Space d)) (a l : (Space d)) :
    higherJet S p xs a l=fderiv ℝ S.field p (directions S.axis (a::l::xs) p) := by
  rw [directions.two S.isOpen S.smoothAxis hp]; rfl

include H in
def freeze [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (xs : List (Space d)) (hI : InactiveThrough S (xs.length+1)) :
    FixedAxis.FrozenPair (S.field p) (S.idempotent p) where
  jet := higherJet S p xs
  exchange a l := by
    rw [higherJet_apply hp,higherJet_apply hp,directions.perm S.isOpen S.smoothAxis (List.Perm.swap l a xs) hp]
  quartic a v := by
    let g := directions S.axis xs
    let b := directional g a
    have hb : ContDiffOn ℝ ∞ b S.domain := directions.smooth S.isOpen S.smoothAxis (a::xs)
    have hi (q : (Space d)) (hq : q ∈ S.domain) : fderiv ℝ S.field q (b q)=0 := hI (a::xs) (by simp) q hq
    have eqn : (fderiv ℝ S.field p).comp (fderiv ℝ b p)=higherJet S p xs a := by
      ext v : 1
      rw [higherJet_apply hp]
      change fderiv ℝ S.field p (directions S.axis (v::a::xs) p)=_
      rw [directions.perm S.isOpen S.smoothAxis (List.Perm.swap a v xs) hp]
    rw [← eqn]; exact inactive_quartic S.isOpen S.smooth hb S.equations.quartic hi hp v
  doubleAxis a l := by
    rw [higherJet_apply hp,LiftedSection.idempotent,K_smul_left,K_smul_right,(S.weighted_ruling hp H.maximizes).1,smul_zero,smul_zero]
  support := by
    intro l b he hn a
    rw [higherJet_apply hp]
    have hperm : (l::xs).Perm (xs++[l]) := by
      simpa only [List.append_nil] using (List.perm_middle (a := l) (l₁ := xs) (l₂ := [])).symm
    rw [directions.perm S.isOpen S.smoothAxis (hperm.cons a) hp]
    exact H.osculating_support hp (a::xs) hI he hn

end HorizontalPatch
end EuclideanMidpointRigidity

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.FixedAxis

private theorem triangle_rigidity {X : Type*} (R : X → X → X → X → X → ℝ)
    (s₁ : ∀ a b i j k, R a b i j k=R b a i j k)
    (s₂ : ∀ a b i j k, R a b i j k=R a i b j k)
    (s₃ : ∀ a b i j k, R a b i j k=R a b i k j)
    (row : ∀ a b i j k, R a b i j k+R a b j i k+R a b k i j=0)
    (a b i j k : X) : R a b i j k=0 := by
  have h01 := row a b i j k
  have h02 := row a i b j k
  have h03 := row a j b i k
  have h04 := row a k b i j
  have h12 := row b i a j k
  have h13 := row b j a i k
  have h14 := row b k a i j
  have h23 := row i j a b k
  have h24 := row i k a b j
  have h34 := row j k a b i
  simp only [s₁,s₂,s₃] at h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 ⊢
  linarith only [h01,h02,h03,h04,h12,h13,h14,h23,h24,h34]

variable {d : ℕ} {c : Cubic d} {u : Space d}

private theorem five_equal (F : SliceFrame c u) (hu : K c u u=u) (P : (Space d) → FrozenPair c u)
    (he : ∀ a b l, (P a).jet b l=(P b).jet a l) {a b l i j k : (Space d)} {s t : ℝ}
    (ha : K c u a=s • a) (hb : K c u b=s • b) (hl : K c u l=s • l)
    (hi : K c u i=s • i) (hj : K c u j=s • j) (hk : K c u k=t • k) (hst : s≠t) :
    (P a).component b l i j k=0 := by
  let V := {v : (Space d) // K c u v=s • v}
  let R := fun (a b l i j : V) ↦ (P a).component b l i j k
  have s₁ (a b l i j : V) : R a b l i j=R b a l i j := by
    dsimp only [R,FrozenPair.component,Quartic.jetEntry]
    rw [he]
  have s₂ (a b l i j : V) : R a b l i j=R a l b i j := (P a).swap_pair _ _ _ _ _
  have s₃ (a b l i j : V) : R a b l i j=R a b l j i := (P a).swap_inner₁ _ _ _ _ _
  have row (a b l i j : V) : R a b l i j+R a b i l j+R a b j l i=0 := by
    have h := (P a).vertex_sum F hu b l i j k
    have hz : (P a).component b k l i j=0 := by
      by_contra hn
      exact hst ((P a).pair_weights F hu b.property hk l.property i.property j.property hn).2.1
    simpa only [hz,add_zero] using h
  exact triangle_rigidity R s₁ s₂ s₃ row ⟨a,ha⟩ ⟨b,hb⟩ ⟨l,hl⟩ ⟨i,hi⟩ ⟨j,hj⟩

theorem third_frozen_zero (F : SliceFrame c u) (hu : K c u u=u) (P : (Space d) → FrozenPair c u)
    (he : ∀ a b l, (P a).jet b l=(P b).jet a l) {a b l i j k : (Space d)} {α β γ ξ η ζ : ℝ}
    (ha : K c u a=α • a) (hb : K c u b=β • b) (hl : K c u l=γ • l)
    (hi : K c u i=ξ • i) (hj : K c u j=η • j) (hk : K c u k=ζ • k) :
    (P a).component b l i j k=0 := by
  by_contra hn
  obtain ⟨hr,hβ,hcase⟩ := (P a).classification F hu hb hl hi hj hk hn
  have hswap : (P a).component b l i j k=(P b).component a l i j k := by
    dsimp only [FrozenPair.component,Quartic.jetEntry]; rw [he]
  have hα := ((P b).pair_weights F hu ha hl hi hj hk (hswap ▸ hn)).2.1
  subst α
  subst β
  have hne : γ≠2*γ := by rcases hr with h|h <;> rw [h] <;> norm_num
  rcases hcase with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact hn (five_equal F hu P he ha hb hl hi hj hk hne)
  · apply hn
    rw [(P a).swap_inner₂ b l i j k]
    exact five_equal F hu P he ha hb hl hi hk hj hne
  · apply hn
    rw [(P a).swap_inner₁ b l i j k,(P a).swap_inner₂ b l j i k]
    exact five_equal F hu P he ha hb hl hj hk hi hne

end EuclideanMidpointRigidity.FixedAxis

end
end

section

noncomputable section
namespace EuclideanMidpointRigidity.HorizontalPatch
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)

include H in
theorem inactive_triple [ScalarJetAmplitude] {p : (Space d)} (hp : p ∈ S.domain) (xs : List (Space d)) (hI : InactiveThrough S (xs.length+2)) (a b l : (Space d)) :
    fderiv ℝ S.field p (directions S.axis (a::b::l::xs) p)=0 := by
  let c := S.field p
  let u := S.idempotent p
  let F := (S.idempotent_frame hp (H.maximizes p hp)).some
  let P := fun v : (Space d) ↦ H.freeze hp (v::xs) hI
  have hP (a b l : (Space d)) : (P a).jet b l=fderiv ℝ S.field p (directions S.axis (a::b::l::xs) p) := by
    change higherJet S p (a::xs) b l=_
    rw [higherJet_apply hp]
    apply congrArg
    apply directions.perm S.isOpen S.smoothAxis _ hp
    exact ((List.Perm.swap a l xs).cons b).trans (List.Perm.swap a b (l::xs))
  have he (a b l : (Space d)) : (P a).jet b l=(P b).jet a l := by
    rw [hP,hP,directions.perm S.isOpen S.smoothAxis (List.Perm.swap b a (l::xs)) hp]
  have hframe (i j k) : (P (F.basis i)).jet (F.basis j) (F.basis k)=0 := by
    apply cubic_zero_of_frame F.basis
    intro m n t
    rw [entryFunctional_eq]
    exact FixedAxis.third_frozen_zero F (S.idempotent_square hp) P he (F.eigen i) (F.eigen j)
      (F.eigen k) (F.eigen m) (F.eigen n) (F.eigen t)
  have extend (x y : (Space d)) (hh : ∀ i, (P x).jet y (F.basis i)=0) (z : (Space d)) : (P x).jet y z=0 := by
    have h : ((P x).jet y).toLinearMap=0 := F.basis.toBasis.ext hh
    exact DFunLike.congr_fun h z
  have h₂ (i) (y z : (Space d)) : (P (F.basis i)).jet y z=0 := by
    rw [(P (F.basis i)).exchange y z]
    apply extend
    intro j
    rw [(P (F.basis i)).exchange z (F.basis j)]
    exact extend _ _ (hframe i j) z
  rw [← hP,he a b l,(P b).exchange a l]
  apply extend
  intro i
  rw [(P b).exchange l (F.basis i),he b (F.basis i) l]
  exact h₂ i b l

include H in
theorem all_inactive [ScalarJetAmplitude] (h₂ : InactiveThrough S 2) (n : ℕ) : InactiveThrough S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hx p hp
    match xs with
    | [] => exact h₂ [] (by simp) p hp
    | [v] => exact h₂ [v] (by simp) p hp
    | [v,w] => exact h₂ [v,w] (by simp) p hp
    | a::b::l::ys =>
      have ht : ys.length+2< n := by simp only [List.length_cons] at hx; omega
      exact H.inactive_triple hp ys (ih _ ht) a b l

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace EuclideanMidpointRigidity.HorizontalPatch
open FixedAxis Quartic
variable {d : ℕ} {S : LiftedSection d} (H : HorizontalPatch S)

include H in
theorem osculation [ScalarJetAmplitude] (initial : EuclideanMidpointRigidity.HorizontalPatch.InactiveThrough S 2) {p : (Space d)} (hp : p ∈ S.domain) (xs : List (Space d)) :
    fderiv ℝ S.field p (directions S.axis xs p)=0 :=
  H.all_inactive initial xs.length xs le_rfl p hp

end EuclideanMidpointRigidity.HorizontalPatch

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

def osculatingSpace (e : (Space d) → (Space d)) (x : (Space d)) : Submodule ℝ (Space d) :=
  Submodule.span ℝ (range fun xs : List (Space d) ↦ directions e xs x)

theorem direction_mem_osculating (e : (Space d) → (Space d)) (x : (Space d)) (xs : List (Space d)) : directions e xs x ∈ osculatingSpace e x :=
  Submodule.subset_span ⟨xs,rfl⟩

structure ParallelSection (W : Set (Space d)) (V : (Space d) → Submodule ℝ (Space d)) (f : (Space d) → (Space d)) : Prop where
  smooth : ContDiffOn ℝ ∞ f W
  value : ∀ x ∈ W, f x ∈ V x
  tangent : ∀ x ∈ W, ∀ v, fderiv ℝ f x v ∈ V x

namespace ParallelSection
variable {W U : Set (Space d)} {V : Space d → Submodule ℝ (Space d)} {f g : Space d → Space d}

theorem mono (F : ParallelSection W V f) (h : U ⊆ W) : ParallelSection U V f :=
  ⟨F.smooth.mono h,fun x hx ↦ F.value x (h hx),fun x hx ↦ F.tangent x (h hx)⟩

theorem zero : ParallelSection W V (fun _ ↦ 0) :=
  ⟨contDiffOn_const,fun x _ ↦ (V x).zero_mem,fun x _ v ↦ by simp⟩

theorem add (hW : IsOpen W) (F : ParallelSection W V f) (G : ParallelSection W V g) :
    ParallelSection W V (fun x ↦ f x+g x) := by
  refine ⟨F.smooth.add G.smooth,fun x hx ↦ (V x).add_mem (F.value x hx) (G.value x hx),?_⟩
  intro x hx v
  rw [fderiv_fun_add ((F.smooth.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
    ((G.smooth.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))]
  exact (V x).add_mem (F.tangent x hx v) (G.tangent x hx v)

theorem smul (hW : IsOpen W) (F : ParallelSection W V f) {c : (Space d) → ℝ} (hc : ContDiffOn ℝ ∞ c W) :
    ParallelSection W V (fun x ↦ c x • f x) := by
  refine ⟨hc.smul F.smooth,fun x hx ↦ (V x).smul_mem _ (F.value x hx),?_⟩
  intro x hx v
  rw [fderiv_fun_smul ((hc.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
    ((F.smooth.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))]
  exact (V x).add_mem ((V x).smul_mem _ (F.tangent x hx v)) ((V x).smul_mem _ (F.value x hx))

theorem sum {ι : Type*} (hW : IsOpen W) (I : Finset ι) (F : ι → (Space d) → (Space d))
    (hf : ∀ i ∈ I, ParallelSection W V (F i)) : ParallelSection W V (fun x ↦ ∑ i ∈ I, F i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero (W := W) (V := V))
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact add hW (hf i (Finset.mem_insert_self ..)) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end ParallelSection

theorem osculating_extension {W : Set (Space d)} {e : (Space d) → (Space d)} (hW : IsOpen W) (he : ContDiffOn ℝ ∞ e W)
    (p : (Space d)) {v : (Space d)} (hv : v ∈ osculatingSpace e p) :
    ∃ f : (Space d) → (Space d), f p=v ∧ ParallelSection W (osculatingSpace e) f := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨xs,rfl⟩ := hw
    exact ⟨directions e xs,rfl,directions.smooth hW he xs,fun x _ ↦ direction_mem_osculating e x xs,
      fun x _ l ↦ direction_mem_osculating e x (l::xs)⟩
  | zero => exact ⟨_,rfl,ParallelSection.zero⟩
  | add a b _ _ ha hb =>
    obtain ⟨f,rfl,hf⟩ := ha
    obtain ⟨g,rfl,hg⟩ := hb
    exact ⟨_,rfl,ParallelSection.add hW hf hg⟩
  | smul c v _ ih =>
    obtain ⟨f,rfl,hf⟩ := ih
    exact ⟨fun x ↦ c • f x,rfl,ParallelSection.smul hW hf contDiffOn_const⟩

theorem maximum_dimension_point {W : Set (Space d)} (hW : W.Nonempty) (V : (Space d) → Submodule ℝ (Space d)) :
    ∃ p ∈ W, ∀ x ∈ W, Module.finrank ℝ (V x)≤ Module.finrank ℝ (V p) := by
  classical
  obtain ⟨x,hx⟩ := hW
  let P := fun n : ℕ ↦ ∃ y ∈ W, Module.finrank ℝ (V y)=n
  have hn (y : (Space d)) : Module.finrank ℝ (V y)≤ Module.finrank ℝ (Space d) := Submodule.finrank_le _
  obtain ⟨p,hp,hr⟩ := Nat.findGreatest_spec (P := P) (hn x) ⟨x,hx,rfl⟩
  exact ⟨p,hp,fun y hy ↦ hr ▸ Nat.le_findGreatest (P := P) (hn y) ⟨y,hy,rfl⟩⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem fixed_osculating_space {W : Set (Space d)} {e : (Space d) → (Space d)} (hW : IsOpen W) (he : ContDiffOn ℝ ∞ e W)
    {p : (Space d)} (hp : p ∈ W) (hmax : ∀ x ∈ W, Module.finrank ℝ (osculatingSpace e x)≤ Module.finrank ℝ (osculatingSpace e p)) :
    ∃ r : ℝ, 0< r ∧ ball p r ⊆ W ∧ ∀ x ∈ ball p r, osculatingSpace e x=osculatingSpace e p := by
  classical
  let V := osculatingSpace e p
  let B := stdOrthonormalBasis ℝ V
  let π := V.orthogonalProjectionOnto
  choose f hf hS using fun i ↦ osculating_extension hW he p (B i).property
  let F := fun x : (Space d) ↦ ∑ i, (innerSL ℝ (B i)).smulRight (f i x)
  have F_apply (x : (Space d)) (v : V) : F x v=∑ i, ⟪B i,v⟫_ℝ • f i x := by
    simp only [F,sum_apply,smulRight_apply,innerSL_apply_apply]
  have fp (v : V) : F p v=(v:(Space d)) := by
    rw [F_apply]
    simpa only [hf,Submodule.coe_sum,Submodule.coe_smul_of_tower] using congrArg ((↑) : V → (Space d)) (B.sum_repr' v)
  have hF : ContDiffOn ℝ ∞ F W := ContDiffOn.sum (s := Finset.univ) (fun i _ ↦ contDiffOn_const.smulRight (hS i).smooth)
  let T := fun x ↦ π.comp (F x)
  have hT : ContDiffOn ℝ ∞ T W := contDiffOn_const.clm_comp hF
  have hTp : T p=ContinuousLinearMap.id ℝ V := by
    ext v : 1
    change π (F p v)=v
    rw [fp]; exact V.orthogonalProjectionOnto_mem_subspace_eq_self v
  have ht : (T p).IsInvertible := hTp ▸ ⟨ContinuousLinearEquiv.refl ℝ V,rfl⟩
  have hnear : ∀ᶠ x in 𝓝 p, (T x).IsInvertible :=
    (hT.contDiffAt (hW.mem_nhds hp)).continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds ht)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hW.mem_nhds hp) hnear)
  let U := ball p r
  have hi : U ⊆ W := fun _ hx ↦ (hball hx).1
  have hinv (x : (Space d)) (hx : x ∈ U) : (T x).IsInvertible := (hball hx).2
  have range_eq (x : (Space d)) (hx : x ∈ U) : LinearMap.range (F x).toLinearMap=osculatingSpace e x := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,rfl⟩
      change F x v ∈ _
      rw [F_apply]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ((hS i).value x (hi hx))
    · have hj : Function.Injective (F x) := fun a b hh ↦ (hinv x hx).injective (congrArg π hh)
      rw [LinearMap.finrank_range_of_inj (show Function.Injective (F x).toLinearMap from hj)]
      exact hmax x (hi hx)
  have inj (x : (Space d)) (hx : x ∈ U) {w : (Space d)} (hw : w ∈ osculatingSpace e x) (hz : π w=0) : w=0 := by
    rw [← range_eq x hx] at hw
    obtain ⟨v,rfl⟩ := hw
    have h₀ : T x v=T x 0 := (show T x v=0 from hz).trans (map_zero _).symm
    rw [(hinv x hx).injective h₀,map_zero]
  have normalized (v : V) : ∀ x ∈ U, (v:(Space d)) ∈ osculatingSpace e x := by
    let c := fun x : (Space d) ↦ (T x).inverse v
    let g := fun x : (Space d) ↦ F x (c x)
    have hI : ContDiffOn ℝ ∞ (fun x ↦ (T x).inverse) U := fun x hx ↦
      ((hinv x hx).contDiffAt_map_inverse.comp x (hT.contDiffAt (hW.mem_nhds (hi hx)))).contDiffWithinAt
    have hc : ContDiffOn ℝ ∞ c U := hI.clm_apply contDiffOn_const
    have hg : ParallelSection U (osculatingSpace e) g := by
      rw [show g=fun x ↦ ∑ i, ⟪B i,c x⟫_ℝ • f i x from funext fun x ↦ F_apply x _]
      exact ParallelSection.sum isOpen_ball _ _ fun i _ ↦ ParallelSection.smul isOpen_ball ((hS i).mono hi)
        (contDiffOn_const.inner ℝ hc)
    have fixed (x : (Space d)) (hx : x ∈ U) : π (g x)=v := (hinv x hx).self_apply_inverse v
    have hd (x : (Space d)) (hx : x ∈ U) : fderiv ℝ g x=0 := by
      have hn : π ∘ g =ᶠ[𝓝 x] fun _ ↦ v := (show ∀ᶠ y in 𝓝 x, y ∈ U from isOpen_ball.mem_nhds hx).mono fixed
      have dπ := π.hasFDerivAt.comp x ((hg.smooth.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have hh := dπ.fderiv.symm.trans (hn.fderiv_eq.trans (hasFDerivAt_const v x).fderiv)
      ext w : 1
      exact inj x hx (hg.tangent x hx w) (DFunLike.congr_fun hh w)
    intro x hx
    have hp' : p ∈ U := mem_ball_self hr
    have eq := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
      (hg.smooth.differentiableOn (by simp)) hd hx hp'
    have gp : g p=(v:(Space d)) := by simp [g,c,hTp,fp]
    rw [← gp,← eq]
    exact hg.value x hx
  refine ⟨r,hr,hi,fun x hx ↦ Eq.symm (Submodule.eq_of_le_of_finrank_le (fun v hv ↦ normalized ⟨v,hv⟩ x hx) (hmax x (hi hx)))⟩

end EuclideanMidpointRigidity

end
end

section

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem HorizontalPatch.fixed_stationary_axis [ScalarJetAmplitude] {S : LiftedSection d} (H : HorizontalPatch S) (hne : S.domain.Nonempty) (initial : EuclideanMidpointRigidity.HorizontalPatch.InactiveThrough S 2) :
    ∃ p ∈ S.domain, ∃ r : ℝ, 0< r ∧ ball p r ⊆ S.domain ∧
      ∀ x ∈ ball p r, fderiv ℝ S.field x (S.idempotent p)=0 := by
  obtain ⟨p,hp,hmax⟩ := maximum_dimension_point hne (osculatingSpace S.axis)
  obtain ⟨r,hr,hU,hfixed⟩ := fixed_osculating_space S.isOpen S.smoothAxis hp hmax
  refine ⟨p,hp,r,hr,hU,?_⟩
  intro x hx
  have hker : osculatingSpace S.axis x ≤ LinearMap.ker (fderiv ℝ S.field x).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨xs,rfl⟩
    exact H.osculation initial (hU hx) xs
  apply hker
  rw [hfixed x hx]
  exact (osculatingSpace S.axis p).smul_mem _ (direction_mem_osculating S.axis p [])

end EuclideanMidpointRigidity

end
end



theorem OMA.solution : OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro scalar d S patch ne initial
  letI : EuclideanMidpointRigidity.ScalarJetAmplitude := scalar
  exact patch.fixed_stationary_axis ne initial
