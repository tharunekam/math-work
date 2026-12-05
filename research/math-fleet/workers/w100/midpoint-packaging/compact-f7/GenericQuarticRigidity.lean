import OMAStatements.S_arxiv_2609_07551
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

theorem two_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X V₁ A : ℝ → V} (hX : ∀ t, HasDerivAt X (V₁ t) t)
    (hV : ∀ t, HasDerivAt V₁ (A t) t) (hA : Continuous A) : ContDiff ℝ 2 X := by
  have dX : deriv X = V₁ := funext fun t => (hX t).deriv
  have dV : deriv V₁ = A := funext fun t => (hV t).deriv
  change ContDiff ℝ (1 + 1) X
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨fun t => (hX t).differentiableAt, by simp, ?_⟩
  rw [dX]
  exact contDiff_one_iff_deriv.mpr ⟨fun t => (hV t).differentiableAt, dV.symm ▸ hA⟩

theorem registered_geodesic {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} {X V A : ℝ → Space d}
    (hX : ∀ t, HasDerivAt X (V t) t) (hV : ∀ t, HasDerivAt V (A t) t)
    (hA : Continuous A) (hΩ : MapsTo X (Icc 0 1) Ω)
    (hforce : ∀ t ∈ Ioo (0:ℝ) 1, A t = -(B (X t) (V t) (V t))) :
    Geodesic Ω B X := by
  refine ⟨hΩ, fun _ _ => (two_derivatives hX hV hA).contDiffAt, ?_⟩
  have dX : deriv X = V := funext fun t => (hX t).deriv
  intro t ht
  rw [dX, (hV t).deriv, hforce t ht, neg_add_cancel]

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

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

@[simp] theorem K_sub_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c - a) u v = K c u v - K a u v := rfl

@[simp] theorem K_neg_coeff (c : (Cubic d)) (u v : (Space d)) : K (-c) u v = -K c u v := rfl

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

namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem hasStrictFDerivAt_acceleration_zero {C : (Space d) → Cubic d} {p : (Space d)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) :
    HasStrictFDerivAt (𝕜 := ℝ) (fun z : (Space d) × (Space d) ↦ -σ • K (C z.1) z.2 z.2) 0 (p, 0) := by
  let z₀ : (Space d) × (Space d) := (p, 0)
  let inc : Cubic d →L[ℝ] ((Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) := (cubicSubspace d).subtypeL
  have hinc := ContinuousLinearMap.hasStrictFDerivAt (𝕜 := ℝ) («E» := Cubic d)
    (F := (Space d) →L[ℝ] (Space d) →L[ℝ] (Space d)) (x := C p) inc
  have hc₀ := HasStrictFDerivAt.comp (𝕜 := ℝ) (f := C)
    (g := fun c : Cubic d => inc c) (f' := fderiv ℝ C p) (g' := inc)
    p hinc (hC.hasStrictFDerivAt one_ne_zero)
  have hc := hc₀.comp (f := fun z : (Space d) × (Space d) => z.1) z₀ (hasStrictFDerivAt_fst (𝕜 := ℝ))
  have hv := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := z₀)
  apply (((hc.clm_apply hv).clm_apply hv).const_smul (-σ)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro z
  simp [z₀, inc]

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

open Set MeasureTheory
open scoped Interval

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem velocity_secant_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖v t - (x 1 - x 0)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (ha 0 (by norm_num))
  have hvc : ContinuousOn v (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  have hvi : IntervalIntegrable v volume 0 1 :=
    hvc.intervalIntegrable_of_Icc (by norm_num)
  have hFTC : (∫ s in (0 : ℝ)..1, v s) = x 1 - x 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hvi
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hx
  have hid : (∫ s in (0 : ℝ)..1, (v t - v s)) = v t - (x 1 - x 0) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hvi,
      intervalIntegral.integral_const, hFTC]
    simp
  rw [← hid]
  have hbound : ∀ s ∈ Ι (0 : ℝ) 1, ‖v t - v s‖ ≤ M := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      have hs'' : s ∈ Ioc (0 : ℝ) 1 := by simpa using hs
      exact ⟨le_of_lt hs''.1, hs''.2⟩
    have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hv u hu).hasDerivWithinAt) ha (convex_Icc (0 : ℝ) 1) hs' ht
    have hdist : ‖t - s‖ ≤ (1 : ℝ) := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [ht.1, hs'.2], by linarith [ht.2, hs'.1]⟩
    exact hmean.trans ((mul_le_mul_of_nonneg_left hdist hM).trans_eq (mul_one M))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

theorem position_chord_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t - ((1 - t) • x 0 + t • x 1)‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg (a 0)).trans (ha 0 (by norm_num))
  let y : ℝ → V := fun s ↦ x s - (x 0 + s • (x 1 - x 0))
  have hy : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt y (v s - (x 1 - x 0)) (Icc (0 : ℝ) 1) s := by
    intro s hs
    simpa [y] using ((hx s hs).fun_sub ((hasDerivAt_id s).smul_const (x 1 - x 0) |>.const_add (x 0))).hasDerivWithinAt
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖v s - (x 1 - x 0)‖ ≤ M :=
    fun s hs ↦ velocity_secant_bound x v a M hx hv ha s hs
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hy hb
    (convex_Icc (0 : ℝ) 1) (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) ht
  have hform : y t - y 0 = x t - ((1 - t) • x 0 + t • x 1) := by
    dsimp [y]
    module
  rw [hform] at hmean
  have hdist : ‖t - 0‖ ≤ (1 : ℝ) := by simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  exact hmean.trans ((mul_le_mul_of_nonneg_left hdist hM).trans_eq (mul_one M))

theorem dirichlet_velocity_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖v t‖ ≤ M := by
  simpa only [hx0, hx1, sub_self, sub_zero] using
    velocity_secant_bound x v a M hx hv ha t ht

theorem dirichlet_position_bound (x v a : ℝ → V) (M : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ M)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖x t‖ ≤ M := by
  simpa only [hx0, hx1, smul_zero, add_zero, sub_zero] using
    position_chord_bound x v a M hx hv ha t ht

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

abbrev UnitInterval := Icc (0 : ℝ) 1
abbrev AccelerationCurve (dim : ℕ) := C(UnitInterval, Space dim)
abbrev PhaseCurve (dim : ℕ) := C(UnitInterval, Space dim × Space dim)

variable {dim : ℕ}

def pathExtend (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  f (projIcc 0 1 (by norm_num) t)

theorem continuous_pathExtend (f : (AccelerationCurve dim)) : Continuous (pathExtend f) :=
  f.continuous.comp continuous_projIcc

theorem pathExtend_mem (f : (AccelerationCurve dim)) (t : ℝ) (ht : t ∈ UnitInterval) :
    pathExtend f t = f ⟨t, ht⟩ := by simp [pathExtend, projIcc_of_mem, ht]

def pathPrimitive (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) := ∫ s in (0 : ℝ)..t, pathExtend f s

theorem hasDerivAt_pathPrimitive (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (pathPrimitive f) (pathExtend f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_pathExtend f).intervalIntegrable _ _)
    (continuous_pathExtend f).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_pathExtend f).continuousAt

theorem continuous_pathPrimitive (f : (AccelerationCurve dim)) : Continuous (pathPrimitive f) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_pathPrimitive f t).continuousAt

def pathSecondPrimitive (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  ∫ s in (0 : ℝ)..t, pathPrimitive f s

theorem hasDerivAt_pathSecondPrimitive (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (pathSecondPrimitive f) (pathPrimitive f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((continuous_pathPrimitive f).intervalIntegrable _ _)
    (continuous_pathPrimitive f).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_pathPrimitive f).continuousAt

def greenPosition (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  pathSecondPrimitive f t - t • pathSecondPrimitive f 1

def greenVelocity (f : (AccelerationCurve dim)) (t : ℝ) : (Space dim) :=
  pathPrimitive f t - pathSecondPrimitive f 1

theorem hasDerivAt_greenPosition (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (greenPosition f) (greenVelocity f t) t := by
  convert! (hasDerivAt_pathSecondPrimitive f t).fun_sub
    ((hasDerivAt_id t).smul_const (pathSecondPrimitive f 1)) using 1
  simp [greenVelocity]

theorem hasDerivAt_greenVelocity (f : (AccelerationCurve dim)) (t : ℝ) :
    HasDerivAt (greenVelocity f) (pathExtend f t) t :=
  (hasDerivAt_pathPrimitive f t).sub_const _

@[simp] theorem greenPosition_zero (f : (AccelerationCurve dim)) : greenPosition f 0 = 0 := by
  simp [greenPosition, pathSecondPrimitive]

@[simp] theorem greenPosition_one (f : (AccelerationCurve dim)) : greenPosition f 1 = 0 := by
  simp [greenPosition]

def greenPath (f : (AccelerationCurve dim)) : (PhaseCurve dim) :=
  ⟨fun t => (greenPosition f t, greenVelocity f t),
    ((continuous_iff_continuousAt.mpr fun t => (hasDerivAt_greenPosition f t).continuousAt).prodMk
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_greenVelocity f t).continuousAt)).comp
      continuous_subtype_val⟩

theorem norm_greenPath_le (f : (AccelerationCurve dim)) : ‖greenPath f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro t
  change max ‖greenPosition f t‖ ‖greenVelocity f t‖ ≤ ‖f‖
  apply max_le
  · exact dirichlet_position_bound (greenPosition f) (greenVelocity f) (pathExtend f) ‖f‖
      (fun t _ => hasDerivAt_greenPosition f t) (fun t _ => hasDerivAt_greenVelocity f t)
      (fun t ht => by rw [pathExtend_mem f t ht]; exact f.norm_coe_le_norm _)
      (greenPosition_zero f) (greenPosition_one f) t t.property
  · exact dirichlet_velocity_bound (greenPosition f) (greenVelocity f) (pathExtend f) ‖f‖
      (fun t _ => hasDerivAt_greenPosition f t) (fun t _ => hasDerivAt_greenVelocity f t)
      (fun t ht => by rw [pathExtend_mem f t ht]; exact f.norm_coe_le_norm _)
      (greenPosition_zero f) (greenPosition_one f) t t.property

theorem pathPrimitive_add (f g : (AccelerationCurve dim)) (t : ℝ) :
    pathPrimitive (f+g) t = pathPrimitive f t + pathPrimitive g t := by
  exact intervalIntegral.integral_add
    ((continuous_pathExtend f).intervalIntegrable _ _) ((continuous_pathExtend g).intervalIntegrable _ _)

theorem pathPrimitive_smul (r : ℝ) (f : (AccelerationCurve dim)) (t : ℝ) :
    pathPrimitive (r • f) t = r • pathPrimitive f t := by
  exact intervalIntegral.integral_smul r _

theorem pathSecondPrimitive_add (f g : (AccelerationCurve dim)) (t : ℝ) :
    pathSecondPrimitive (f+g) t = pathSecondPrimitive f t + pathSecondPrimitive g t := by
  simp only [pathSecondPrimitive, pathPrimitive_add]
  exact intervalIntegral.integral_add
    ((continuous_pathPrimitive f).intervalIntegrable _ _) ((continuous_pathPrimitive g).intervalIntegrable _ _)

theorem pathSecondPrimitive_smul (r : ℝ) (f : (AccelerationCurve dim)) (t : ℝ) :
    pathSecondPrimitive (r • f) t = r • pathSecondPrimitive f t := by
  simp only [pathSecondPrimitive, pathPrimitive_smul, intervalIntegral.integral_smul]

def greenLinear : (AccelerationCurve dim) →ₗ[ℝ] (PhaseCurve dim) where
  toFun := greenPath
  map_add' f g := by
    ext t : 1
    apply Prod.ext <;> simp [greenPath, greenPosition, greenVelocity,
      pathPrimitive_add, pathSecondPrimitive_add] <;> module
  map_smul' r f := by
    ext t : 1
    apply Prod.ext <;> simp [greenPath, greenPosition, greenVelocity,
      pathPrimitive_smul, pathSecondPrimitive_smul] <;> module

def greenOperator : (AccelerationCurve dim) →L[ℝ] (PhaseCurve dim) :=
  greenLinear.mkContinuous 1 (fun f => by
    change ‖greenPath f‖ ≤ 1 * ‖f‖
    simpa using norm_greenPath_le f)

@[simp] theorem greenOperator_apply (f : (AccelerationCurve dim)) (t : UnitInterval) :
    greenOperator f t = (greenPosition f t, greenVelocity f t) := rfl

theorem norm_greenOperator_le : ‖greenOperator (dim := dim)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖greenPath f‖ ≤ 1 * ‖f‖
  simpa using norm_greenPath_le f

end EuclideanMidpointRigidity
end
end

section

open Set Metric

namespace EuclideanMidpointRigidity
variable {d : ℕ}

def IsGeodesicSegment (C : (Space d) → (Cubic d)) (σ : ℝ) (γ v : ℝ → (Space d)) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (v t) t) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (-σ • K (C (γ t)) (v t) (v t)) t)

def IsShortGeodesic (C : (Space d) → (Cubic d)) (σ : ℝ) (p : (Space d)) (r : ℝ)
    (P Q : (Space d)) (γ v : ℝ → (Space d)) : Prop :=
  IsGeodesicSegment C σ γ v ∧ γ 0 = P ∧ γ 1 = Q ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - p‖ < r ∧ ‖v t‖ < r

def IsCanonicalLocalMidpoint (Ω : Set (Space d)) (C : (Space d) → (Cubic d)) (σ : ℝ)
    (p : (Space d)) (r : ℝ) (W : Set ((Space d) × (Space d))) (A : (Space d) → (Space d) → (Space d)) : Prop :=
  0 < r ∧ ball p r ⊆ Ω ∧ IsOpen W ∧ (p, p) ∈ W ∧
  ∀ P Q, (P, Q) ∈ W → ∃ γ v,
    IsShortGeodesic C σ p r P Q γ v ∧ A P Q = γ midpointTime ∧
    ∀ γ' v', IsShortGeodesic C σ p r P Q γ' v' →
      ∀ t ∈ Icc (0 : ℝ) 1, γ' t = γ t ∧ v' t = v t

def LocalMidpointInvariance (Ω : Set (Space d)) (C : (Space d) → (Cubic d)) : Prop :=
  ∀ p ∈ Ω, ∃ rPlus rMinus W APlus AMinus,
    IsCanonicalLocalMidpoint Ω C 1 p rPlus W APlus ∧
    IsCanonicalLocalMidpoint Ω C (-1) p rMinus W AMinus ∧
    ∀ P Q, (P, Q) ∈ W → APlus P Q + AMinus P Q = P + Q

def ArbitrarilyShortComplementaryPairs (C : (Space d) → (Cubic d)) (p : (Space d)) : Prop :=
  ∀ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ P Q,
    P ∈ ball p δ → Q ∈ ball p δ → ∃ γPlus vPlus γMinus vMinus,
      IsShortGeodesic C 1 p r P Q γPlus vPlus ∧
      IsShortGeodesic C (-1) p r P Q γMinus vMinus ∧
      γPlus (1/2) + γMinus (1/2) = P + Q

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

def BallPath (p : V) (r : ℝ) := closedBall (ContinuousMap.const T p) r

omit [NormedSpace ℝ V] [CompleteSpace V] in
theorem path_mem_ball {p : V} {r : ℝ} (y : BallPath (T := T) p r) (t : T) :
    y.1 t ∈ closedBall p r := by
  exact (ContinuousMap.dist_apply_le_dist t).trans y.2

def composeBallPath {p : V} {r : ℝ} {F : V → W} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBall p r)) (y : BallPath (T := T) p r) : C(T, W) :=
  ⟨F ∘ y.1, hF.continuousOn.comp_continuous y.1.continuous (path_mem_ball y)⟩

omit [NormedSpace ℝ W] [NormedSpace ℝ V] [CompleteSpace V] in
private theorem composeBallPath_dist {p : V} {r : ℝ} {F : V → W} {L : ℝ≥0}
    (hF : LipschitzOnWith L F (closedBall p r)) (y z : BallPath (T := T) p r) :
    dist (composeBallPath hF y) (composeBallPath hF z) ≤ L * dist y z := by
  apply (ContinuousMap.dist_le (mul_nonneg L.coe_nonneg (dist_nonneg))).mpr
  intro t
  exact (hF.dist_le_mul (y.1 t) (path_mem_ball y t) (z.1 t) (path_mem_ball z t)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) L.coe_nonneg)

omit [NormedSpace ℝ W] [NormedSpace ℝ V] [CompleteSpace V] in
private theorem composeBallPath_norm {p : V} {r : ℝ} (hr : 0 ≤ r)
    {F : V → W} {L : ℝ≥0} (hF : LipschitzOnWith L F (closedBall p r)) (hFp : F p = 0)
    (y : BallPath (T := T) p r) : ‖composeBallPath hF y‖ ≤ L * r := by
  apply (ContinuousMap.norm_le _ (mul_nonneg L.coe_nonneg hr)).mpr
  intro t
  have h := hF.dist_le_mul (y.1 t) (path_mem_ball y t) p (mem_closedBall_self hr)
  have h' : ‖F (y.1 t)‖ ≤ L * dist (y.1 t) p := by simpa [hFp] using h
  exact h'.trans (mul_le_mul_of_nonneg_left (path_mem_ball y t) L.coe_nonneg)

theorem exists_unique_green_path
    (G : C(T, W) →L[ℝ] C(T, V)) (p : V) (r : ℝ) (hr : 0 ≤ r)
    (F : V → W) (L : ℝ≥0) (hF : LipschitzOnWith L F (closedBall p r))
    (hFp : F p = 0) (hsmall : ‖G‖ * (L : ℝ) ≤ 1 / 2)
    (a : C(T, V)) (ha : dist a (ContinuousMap.const T p) ≤ r / 2) :
    ∃! y : BallPath (T := T) p r, y.1 = a + G (composeBallPath hF y) := by
  have hmaps (y : BallPath (T := T) p r) :
      a + G (composeBallPath hF y) ∈ closedBall (ContinuousMap.const T p) r := by
    have hb := G.le_opNorm (composeBallPath hF y)
    have hc := composeBallPath_norm hr hF hFp y
    have hbound : ‖G (composeBallPath hF y)‖ ≤ r / 2 := by
      calc
        ‖G (composeBallPath hF y)‖ ≤ ‖G‖ * ‖composeBallPath hF y‖ := hb
        _ ≤ ‖G‖ * (L * r) := mul_le_mul_of_nonneg_left hc (norm_nonneg G)
        _ ≤ r / 2 := by nlinarith [mul_le_mul_of_nonneg_right hsmall hr]
    calc
      dist (a + G (composeBallPath hF y)) (ContinuousMap.const T p)
          ≤ dist (a + G (composeBallPath hF y)) a + dist a (ContinuousMap.const T p) :=
        dist_triangle _ _ _
      _ = ‖G (composeBallPath hF y)‖ + dist a (ContinuousMap.const T p) := by simp
      _ ≤ r := by linarith
  let f : BallPath (T := T) p r → BallPath (T := T) p r := fun y =>
    ⟨a + G (composeBallPath hF y), hmaps y⟩
  have hf : ContractingWith (1 / 2 : ℝ≥0) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro y z
    change dist (a + G (composeBallPath hF y)) (a + G (composeBallPath hF z)) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist y z
    rw [dist_add_left]
    calc
      dist (G (composeBallPath hF y)) (G (composeBallPath hF z))
          ≤ ‖G‖ * dist (composeBallPath hF y) (composeBallPath hF z) := by
            simpa only [dist_eq_norm, map_sub] using
              G.le_opNorm (composeBallPath hF y - composeBallPath hF z)
      _ ≤ ‖G‖ * (L * dist y z) :=
        mul_le_mul_of_nonneg_left (composeBallPath_dist hF y z) (norm_nonneg G)
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist y z := by
        norm_num
        nlinarith [mul_le_mul_of_nonneg_right hsmall (dist_nonneg (x := y) (y := z))]
  let : Nonempty (BallPath (T := T) p r) := ⟨⟨ContinuousMap.const T p, mem_closedBall_self hr⟩⟩
  let : CompleteSpace (BallPath (T := T) p r) := isClosed_closedBall.completeSpace_coe
  refine ⟨hf.fixedPoint f, ?_, ?_⟩
  · exact (congrArg Subtype.val hf.fixedPoint_isFixedPt).symm
  · intro y hy
    apply hf.fixedPoint_unique
    apply Subtype.ext
    exact hy.symm

end PathContraction

def affinePhase (P Q : (Space dim)) : (PhaseCurve dim) :=
  ⟨fun t => (P + (t : ℝ) • (Q - P), Q - P), by fun_prop⟩

theorem affinePhase_near (p P Q : (Space dim)) {r : ℝ} (hr : 0 ≤ r)
    (hP : dist P p ≤ r / 8) (hQ : dist Q p ≤ r / 8) :
    dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 2 := by
  have hd : ‖Q - P‖ ≤ r / 4 := by
    calc
      ‖Q - P‖ = dist Q P := (dist_eq_norm Q P).symm
      _ ≤ dist Q p + dist p P := dist_triangle _ _ _
      _ ≤ r / 4 := by rw [dist_comm p P]; linarith
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ r / 2)).mpr
  intro t
  change max (dist (P + (t : ℝ) • (Q - P)) p) (dist (Q-P) 0) ≤ r / 2
  apply max_le
  · calc
      dist (P + (t : ℝ) • (Q - P)) p
          ≤ dist (P + (t : ℝ) • (Q - P)) P + dist P p := dist_triangle _ _ _
      _ = (t : ℝ) * ‖Q - P‖ + dist P p := by
        simp [norm_smul, abs_of_nonneg t.property.1]
      _ ≤ r / 2 := by
        have ht := mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg (Q-P))
        nlinarith
  · simpa using hd.trans (by linarith : r / 4 ≤ r / 2)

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

theorem fixed_green_isGeodesic (C : (Space dim) → (Cubic dim)) (σ : ℝ) (p P Q : (Space dim)) (r : ℝ)
    {L : ℝ≥0}
    (hF : LipschitzOnWith L (fun z : (Space dim × Space dim) => -σ • K (C z.1) z.2 z.2)
      (closedBall (p, (0 : (Space dim))) r))
    (y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r)
    (hy : y.1 = affinePhase P Q + greenOperator (composeBallPath hF y)) :
    IsGeodesicSegment C σ (bvpPosition P Q (composeBallPath hF y))
      (bvpVelocity P Q (composeBallPath hF y)) ∧
    ∀ t (ht : t ∈ UnitInterval),
      (bvpPosition P Q (composeBallPath hF y) t,
        bvpVelocity P Q (composeBallPath hF y) t) = y.1 ⟨t, ht⟩ := by
  have hpath (t : ℝ) (ht : t ∈ UnitInterval) :
      (bvpPosition P Q (composeBallPath hF y) t,
        bvpVelocity P Q (composeBallPath hF y) t) = y.1 ⟨t, ht⟩ := by
    simpa [affinePhase, bvpPosition, bvpVelocity, greenOperator_apply] using
      (congrArg (fun z : (PhaseCurve dim) => z ⟨t, ht⟩) hy).symm
  refine ⟨⟨fun t _ => hasDerivAt_bvpPosition P Q _ t, ?_⟩, hpath⟩
  intro t ht
  have hacc : pathExtend (composeBallPath hF y) t =
      -σ • K (C (bvpPosition P Q (composeBallPath hF y) t))
        (bvpVelocity P Q (composeBallPath hF y) t)
        (bvpVelocity P Q (composeBallPath hF y) t) := by
    rw [pathExtend_mem _ t ht]
    change -σ • K (C (y.1 ⟨t, ht⟩).1) (y.1 ⟨t, ht⟩).2 (y.1 ⟨t, ht⟩).2 = _
    rw [← hpath t ht]
  simpa only [hacc] using hasDerivAt_bvpVelocity P Q (composeBallPath hF y) t

def segmentPhasePath {C : (Space dim) → (Cubic dim)} {σ : ℝ} {γ v : ℝ → (Space dim)}
    (hg : IsGeodesicSegment C σ γ v) : (PhaseCurve dim) :=
  ⟨fun t => (γ t, v t),
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn γ UnitInterval from fun t ht => (hg.1 t ht).continuousAt.continuousWithinAt)).prodMk
    (continuousOn_iff_continuous_domRestrict.mp
      (show ContinuousOn v UnitInterval from fun t ht => (hg.2 t ht).continuousAt.continuousWithinAt))⟩

theorem short_path_mem {C : (Space dim) → (Cubic dim)} {σ : ℝ} {p P Q : (Space dim)} {r : ℝ}
    (hr : 0 ≤ r) {γ v : ℝ → (Space dim)} (h : IsShortGeodesic C σ p r P Q γ v) :
    segmentPhasePath h.1 ∈ closedBall (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) r := by
  apply (ContinuousMap.dist_le hr).mpr
  intro t
  change max (dist (γ t) p) (dist (v t) 0) ≤ r
  apply max_le
  · simpa only [dist_eq_norm] using (h.2.2.2 t t.property).1.le
  · simpa using (h.2.2.2 t t.property).2.le

theorem actual_geodesic_is_fixed {C : (Space dim) → (Cubic dim)} {σ : ℝ} {p P Q : (Space dim)} {r : ℝ}
    (hr : 0 ≤ r) {L : ℝ≥0}
    (hF : LipschitzOnWith L (fun z : (Space dim × Space dim) => -σ • K (C z.1) z.2 z.2)
      (closedBall (p, (0 : (Space dim))) r))
    {γ v : ℝ → (Space dim)} (h : IsShortGeodesic C σ p r P Q γ v) :
    let y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
      ⟨segmentPhasePath h.1, short_path_mem hr h⟩
    y.1 = affinePhase P Q + greenOperator (composeBallPath hF y) := by
  let y : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
    ⟨segmentPhasePath h.1, short_path_mem hr h⟩
  let a := composeBallPath hF y
  let xdiff := fun t => γ t - bvpPosition P Q a t
  let vdiff := fun t => v t - bvpVelocity P Q a t
  have hx (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt xdiff (vdiff t) t :=
    (h.1.1 t ht).fun_sub (hasDerivAt_bvpPosition P Q a t)
  have hv (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt vdiff 0 t := by
    have he : pathExtend a t = -σ • K (C (γ t)) (v t) (v t) := by
      rw [pathExtend_mem a t ht]
      rfl
    simpa only [he, sub_self, vdiff, Pi.sub_apply] using (h.1.2 t ht).fun_sub (hasDerivAt_bvpVelocity P Q a t)
  have h0 : xdiff 0 = 0 := by simp [xdiff, h.2.1]
  have h1 : xdiff 1 = 0 := by simp [xdiff, h.2.2.1]
  have hpos (t : ℝ) (ht : t ∈ UnitInterval) : γ t = bvpPosition P Q a t := by
    exact sub_eq_zero.mp (dirichlet_unique xdiff vdiff hx hv h0 h1 t ht)
  have hvel (t : ℝ) (ht : t ∈ UnitInterval) : v t = bvpVelocity P Q a t := by
    have hb := dirichlet_velocity_bound xdiff vdiff (fun _ => (0 : (Space dim))) 0
      hx hv (by simp) h0 h1 t ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  change y.1 = _
  ext t : 1
  apply Prod.ext
  · change γ t = bvpPosition P Q a t
    exact hpos t t.property
  · change v t = bvpVelocity P Q a t
    exact hvel t t.property

theorem exists_unique_short_geodesic {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ r > (0 : ℝ), r ≤ η ∧ ∃ δ > (0 : ℝ), ∀ P Q,
      P ∈ ball p δ → Q ∈ ball p δ → ∃ γ v,
        IsShortGeodesic C σ p r P Q γ v ∧
        ∀ γ' v', IsShortGeodesic C σ p r P Q γ' v' →
          ∀ t ∈ UnitInterval, γ' t = γ t ∧ v' t = v t := by
  let F : (Space dim × Space dim) → (Space dim) := fun z => -σ • K (C z.1) z.2 z.2
  have hFp : F (p, 0) = 0 := by simp [F, K]
  obtain ⟨S, hS, hLip⟩ := (hasStrictFDerivAt_acceleration_zero hC σ).exists_lipschitzOnWith_of_nnnorm_lt (1 / 4 : ℝ≥0) (by norm_num)
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp hS
  let r := min (ε / 2) η
  have hr : 0 < r := lt_min (by positivity) hη
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrη : r ≤ η := min_le_right _ _
  have hFr : LipschitzOnWith (1 / 4 : ℝ≥0) F (closedBall (p, (0 : (Space dim))) r) :=
    hLip.mono (fun z hz => hεS (lt_of_le_of_lt hz hrε))
  refine ⟨r, hr, hrη, r / 16, by positivity, ?_⟩
  intro P Q hP hQ
  have ha : dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 4 := by
    have h := affinePhase_near p P Q (r := r / 2) (by positivity)
      (by change dist P p < r / 16 at hP; linarith)
      (by change dist Q p < r / 16 at hQ; linarith)
    linarith
  have hsmall : ‖greenOperator (dim := dim)‖ * ((1 / 4 : ℝ≥0) : ℝ) ≤ 1 / 2 := by
    norm_num
    nlinarith [norm_greenOperator_le (dim := dim)]
  obtain ⟨y, hy, huniq⟩ := exists_unique_green_path greenOperator (p, (0 : (Space dim))) r hr.le
    F (1 / 4) hFr hFp hsmall (affinePhase P Q) (ha.trans (by linarith))
  let a := composeBallPath hFr y
  let γ := bvpPosition P Q a
  let v := bvpVelocity P Q a
  obtain ⟨hgeom, hpath⟩ := fixed_green_isGeodesic C σ p P Q r hFr y hy
  have hGbound : ‖greenOperator a‖ ≤ r / 4 := by
    have hn := composeBallPath_norm hr.le hFr hFp y
    have hg := norm_greenPath_le a
    change ‖greenPath a‖ ≤ r / 4
    norm_num at hn
    exact hg.trans (by simpa [a, div_eq_mul_inv, mul_comm] using hn)
  have hnear : dist y.1 (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ≤ r / 2 := by
    rw [hy]
    calc
      dist (affinePhase P Q + greenOperator a) (ContinuousMap.const UnitInterval (p, (0 : (Space dim))))
          ≤ dist (affinePhase P Q + greenOperator a) (affinePhase P Q) +
            dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) := dist_triangle _ _ _
      _ = ‖greenOperator a‖ + dist (affinePhase P Q) (ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) := by simp
      _ ≤ r / 2 := by linarith
  have hshort : IsShortGeodesic C σ p r P Q γ v := by
    refine ⟨hgeom, bvpPosition_zero P Q a, bvpPosition_one P Q a, ?_⟩
    intro t ht
    have hb := (ContinuousMap.dist_apply_le_dist (f := y.1)
      (g := ContinuousMap.const UnitInterval (p, (0 : (Space dim)))) ⟨t, ht⟩).trans hnear
    rw [← hpath t ht] at hb
    change max (dist (γ t) p) (dist (v t) 0) ≤ r / 2 at hb
    have hb1 := (max_le_iff.mp hb).1
    have hb2 := (max_le_iff.mp hb).2
    constructor
    · rw [dist_eq_norm] at hb1
      linarith
    · rw [dist_zero_right] at hb2
      linarith
  refine ⟨γ, v, hshort, ?_⟩
  intro γ' v' hg' t ht
  let y' : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r :=
    ⟨segmentPhasePath hg'.1, short_path_mem hr.le hg'⟩
  have hfix : y'.1 = affinePhase P Q + greenOperator (composeBallPath hFr y') :=
    actual_geodesic_is_fixed hr.le hFr hg'
  have he : y' = y := huniq y' hfix
  have heval := congrArg (fun z : BallPath (T := UnitInterval) (p, (0 : (Space dim))) r => z.1 ⟨t, ht⟩) he
  change (γ' t, v' t) = y.1 ⟨t, ht⟩ at heval
  rw [← hpath t ht] at heval
  exact ⟨congrArg Prod.fst heval, congrArg Prod.snd heval⟩

end
end EuclideanMidpointRigidity
end

section

open Set Metric

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem IsShortGeodesic.mono_radius {C : (Space dim) → (Cubic dim)} {σ r s : ℝ}
    {p P Q : (Space dim)} {γ v : ℝ → (Space dim)}
    (h : IsShortGeodesic C σ p r P Q γ v) (hrs : r ≤ s) :
    IsShortGeodesic C σ p s P Q γ v := by
  obtain ⟨hg,h0,h1,hb⟩ := h
  refine ⟨hg,h0,h1,fun t ht => ?_⟩
  exact ⟨(hb t ht).1.trans_le hrs, (hb t ht).2.trans_le hrs⟩

theorem arbitrarilyShortPairs_of_canonical
    {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hlocal : LocalMidpointInvariance Ω C) (hp : p ∈ Ω)
    (hexists : ∀ σ ∈ ({1,-1} : Set ℝ), ∀ r > (0 : ℝ),
      ∃ δ > (0 : ℝ), ∀ P Q, P ∈ ball p δ → Q ∈ ball p δ →
        ∃ γ v, IsShortGeodesic C σ p r P Q γ v) :
    ArbitrarilyShortComplementaryPairs C p := by
  obtain ⟨rp,rm,W,Ap,Am,hAp,hAm,hcomp⟩ := hlocal p hp
  obtain ⟨hrp,_,hW,hpp,hplus⟩ := hAp
  obtain ⟨hrm,_,_,_,hminus⟩ := hAm
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hW (p,p) hpp
  intro r hr
  let s := min r (min rp rm)
  have hs : 0 < s := lt_min hr (lt_min hrp hrm)
  obtain ⟨dp,hdp,hpSol⟩ := hexists 1 (by simp) s hs
  obtain ⟨dm,hdm,hmSol⟩ := hexists (-1) (by simp) s hs
  refine ⟨min e (min dp dm),lt_min he (lt_min hdp hdm),?_⟩
  intro P Q hP hQ
  have hPe : P ∈ ball p e := mem_ball.mpr ((mem_ball.mp hP).trans_le (min_le_left _ _))
  have hQe : Q ∈ ball p e := mem_ball.mpr ((mem_ball.mp hQ).trans_le (min_le_left _ _))
  have hPQ : (P,Q) ∈ W := hball (by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hPe) (mem_ball.mp hQe))
  have hPp : P ∈ ball p dp := mem_ball.mpr
    ((mem_ball.mp hP).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hQp : Q ∈ ball p dp := mem_ball.mpr
    ((mem_ball.mp hQ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hPm : P ∈ ball p dm := mem_ball.mpr
    ((mem_ball.mp hP).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hQm : Q ∈ ball p dm := mem_ball.mpr
    ((mem_ball.mp hQ).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨γp,vp,hgp⟩ := hpSol P Q hPp hQp
  obtain ⟨γm,vm,hgm⟩ := hmSol P Q hPm hQm
  obtain ⟨γp',vp',_,hmp,hup⟩ := hplus P Q hPQ
  obtain ⟨γm',vm',_,hmm,hum⟩ := hminus P Q hPQ
  have heqp := (hup γp vp (hgp.mono_radius ((min_le_right _ _).trans (min_le_left _ _)))
    (1/2) (by norm_num)).1
  have heqm := (hum γm vm (hgm.mono_radius ((min_le_right _ _).trans (min_le_right _ _)))
    (1/2) (by norm_num)).1
  refine ⟨γp,vp,γm,vm,hgp.mono_radius (min_le_left _ _),
    hgm.mono_radius (min_le_left _ _),?_⟩
  rw [heqp,heqm,←hmp,←hmm]
  exact hcomp P Q hPQ

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped ContDiff

noncomputable section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem exists_arbitrarily_short_geodesic {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ P Q, P ∈ ball p δ → Q ∈ ball p δ →
      ∃ γ v, IsShortGeodesic C σ p r P Q γ v := by
  obtain ⟨s,hs,hsr,δ,hδ,hsol⟩ := exists_unique_short_geodesic hC σ r hr
  refine ⟨δ,hδ,fun P Q hP hQ => ?_⟩
  obtain ⟨γ,v,hg,_⟩ := hsol P Q hP hQ
  exact ⟨γ,v,hg.mono_radius hsr⟩

theorem localMidpointInvariance_arbitrarilyShort
    {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω)
    (hlocal : LocalMidpointInvariance Ω C) : ArbitrarilyShortComplementaryPairs C p := by
  apply arbitrarilyShortPairs_of_canonical hlocal hp
  intro σ _ r hr
  apply exists_arbitrarily_short_geodesic _ σ r hr
  exact ((hC p hp).contDiffAt (hΩ.mem_nhds hp)).of_le (by norm_num)

theorem exists_canonical_local_midpoint {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffAt ℝ 1 C p) (σ : ℝ) :
    ∃ r W A, IsCanonicalLocalMidpoint Ω C σ p r W A := by
  classical
  obtain ⟨η,hη,hηΩ⟩ := Metric.isOpen_iff.mp hΩ p hp
  obtain ⟨r,hr,hrη,δ,hδ,hsol⟩ := exists_unique_short_geodesic hC σ η hη
  let W : Set ((Space dim) × (Space dim)) := ball p δ ×ˢ ball p δ
  let A : (Space dim) → (Space dim) → (Space dim) := fun P Q =>
    if h : (P,Q) ∈ W then (Classical.choose (hsol P Q h.1 h.2)) (1/2) else 0
  refine ⟨r,W,A,hr,fun x hx => hηΩ (ball_subset_ball hrη hx),
    isOpen_ball.prod isOpen_ball,⟨mem_ball_self hδ,mem_ball_self hδ⟩,?_⟩
  intro P Q hPQ
  let sol := hsol P Q hPQ.1 hPQ.2
  refine ⟨Classical.choose sol,Classical.choose (Classical.choose_spec sol),
    (Classical.choose_spec (Classical.choose_spec sol)).1,?_,
    (Classical.choose_spec (Classical.choose_spec sol)).2⟩
  simp only [A, dif_pos hPQ]

end EuclideanMidpointRigidity
end
end

section

open Set Metric Filter
open scoped ContDiff Topology

namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem IsCanonicalLocalMidpoint.restrict {Ω : Set (Space d)} {C : (Space d) → Cubic d}
    {σ r : ℝ} {p : (Space d)} {W U : Set ((Space d) × (Space d))} {A : (Space d) → (Space d) → (Space d)}
    (h : IsCanonicalLocalMidpoint Ω C σ p r W A)
    (hU : IsOpen U) (hpp : (p,p) ∈ U) (hsub : U ⊆ W) :
    IsCanonicalLocalMidpoint Ω C σ p r U A :=
  ⟨h.1, h.2.1, hU, hpp, fun P Q hPQ ↦ h.2.2.2.2 P Q (hsub hPQ)⟩

end EuclideanMidpointRigidity
end

section

open Set Metric
open scoped ContDiff
namespace EuclideanMidpointRigidity
variable {d : ℕ}

theorem localMidpointInvariance_of_pairs {Ω : Set (Space d)} {C : (Space d) → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (h : ∀ p ∈ Ω, ArbitrarilyShortComplementaryPairs C p) :
    LocalMidpointInvariance Ω C := by
  intro p hp
  have hd : ContDiffAt ℝ 1 C p := (hC.contDiffAt (hΩ.mem_nhds hp)).of_le (by first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | exact_mod_cast (le_top : (_ : ENat) ≤ ⊤) | simp)
  obtain ⟨r,U,A,hA⟩ := exists_canonical_local_midpoint hΩ hp hd 1
  obtain ⟨s,V,B,hB⟩ := exists_canonical_local_midpoint hΩ hp hd (-1)
  obtain ⟨δ,hδ,hs⟩ := h p hp (min r s) (lt_min hA.1 hB.1)
  let W := (U ∩ V) ∩ ball p δ ×ˢ ball p δ
  have hW : IsOpen W := (hA.2.2.1.inter hB.2.2.1).inter (isOpen_ball.prod isOpen_ball)
  have hpp : (p,p) ∈ W := ⟨⟨hA.2.2.2.1,hB.2.2.2.1⟩,mem_ball_self hδ,mem_ball_self hδ⟩
  refine ⟨r,s,W,A,B,hA.restrict hW hpp (fun _ h ↦ h.1.1),hB.restrict hW hpp (fun _ h ↦ h.1.2),?_⟩
  intro P Q hPQ
  obtain ⟨γ,v,η,w,h₁,h₂,hm⟩ := hs P Q hPQ.2.1 hPQ.2.2
  obtain ⟨_,_,_,ha,hu⟩ := hA.2.2.2.2 P Q hPQ.1.1
  obtain ⟨_,_,_,hb,hv⟩ := hB.2.2.2.2 P Q hPQ.1.2
  have ht : midpointTime ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num [midpointTime]
  rw [ha,hb,← (hu γ v (h₁.mono_radius (min_le_left _ _)) _ ht).1,← (hv η w (h₂.mono_radius (min_le_right _ _)) _ ht).1]
  exact hm

end EuclideanMidpointRigidity

end

section

open Set Metric
open scoped ContDiff
open OMA.S_arxiv_2609_07551

noncomputable section
namespace MidpointCatalogBridge
open EuclideanMidpointRigidity (Cubic IsShortGeodesic IsGeodesicSegment
  AccelerationCurve UnitInterval pathExtend pathExtend_mem continuous_pathExtend
  bvpPosition bvpVelocity hasDerivAt_bvpPosition hasDerivAt_bvpVelocity
  dirichlet_unique dirichlet_velocity_bound)

theorem short_registered {d : ℕ} {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    {C : Space d → Cubic d} {p P Q : Space d} {r σ : ℝ} {γ v : ℝ → Space d}
    (h : IsShortGeodesic C σ p r P Q γ v) (hb : ball p r ⊆ Ω)
    (continuous_force : ∀ g w : ℝ → Space d, ContinuousOn g UnitInterval →
      ContinuousOn w UnitInterval → MapsTo g UnitInterval Ω →
      ContinuousOn (fun t => -(B (g t) (w t) (w t))) UnitInterval)
    (force : ∀ x ∈ Ω, ∀ u, -σ • EuclideanMidpointRigidity.K (C x) u u = -(B x u u)) :
    ∃ X, Geodesic Ω B X ∧ (∀ t ∈ UnitInterval, X t = γ t) ∧
      ∀ t ∈ UnitInterval, deriv X t = v t := by
  have hγΩ (t : ℝ) (ht : t ∈ UnitInterval) : γ t ∈ Ω :=
    hb (by simpa [mem_ball, dist_eq_norm] using (h.2.2.2 t ht).1)
  have hγ : ContinuousOn γ UnitInterval := fun t ht => (h.1.1 t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v UnitInterval := fun t ht => (h.1.2 t ht).continuousAt.continuousWithinAt
  let a : AccelerationCurve d :=
    ⟨fun t => -(B (γ t) (v t) (v t)), continuousOn_iff_continuous_domRestrict.mp
      (continuous_force γ v hγ hv hγΩ)⟩
  have ha (t : ℝ) (ht : t ∈ UnitInterval) :
      pathExtend a t = -(B (γ t) (v t) (v t)) := by rw [pathExtend_mem a t ht]; rfl
  let X := bvpPosition P Q a
  let V := bvpVelocity P Q a
  let xd := fun t => γ t - X t
  let vd := fun t => v t - V t
  have hx (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt xd (vd t) t :=
    (h.1.1 t ht).fun_sub (hasDerivAt_bvpPosition P Q a t)
  have hy (t : ℝ) (ht : t ∈ UnitInterval) : HasDerivAt vd 0 t := by
    have hh := (h.1.2 t ht).fun_sub (hasDerivAt_bvpVelocity P Q a t)
    simpa only [vd, V, ha t ht, force (γ t) (hγΩ t ht) (v t), sub_self] using hh
  have hz : xd 0 = 0 := by simp [xd, X, h.2.1]
  have ho : xd 1 = 0 := by simp [xd, X, h.2.2.1]
  have hpos (t : ℝ) (ht : t ∈ UnitInterval) : X t = γ t :=
    (sub_eq_zero.mp (dirichlet_unique xd vd hx hy hz ho t ht)).symm
  have hvel (t : ℝ) (ht : t ∈ UnitInterval) : V t = v t := by
    have hbnd := dirichlet_velocity_bound xd vd (fun _ => 0) 0 hx hy (by simp) hz ho t ht
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbnd (norm_nonneg _)))).symm
  refine ⟨X, registered_geodesic (hasDerivAt_bvpPosition P Q a)
    (hasDerivAt_bvpVelocity P Q a) (continuous_pathExtend a) ?_ ?_, hpos, ?_⟩
  · intro t ht
    rw [hpos t ht]
    exact hγΩ t ht
  · intro t ht
    have ht' : t ∈ UnitInterval := ⟨ht.1.le,ht.2.le⟩
    change pathExtend a t = -(B (X t) (V t) (V t))
    rw [hpos t ht', hvel t ht', ha t ht']
  · intro t ht
    exact (hasDerivAt_bvpPosition P Q a t).deriv.trans (hvel t ht)

theorem canonical_of_registered {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hB : ContinuousOn B Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (agree : ∀ x ∈ Ω, (C x : ConnectionTensor d) = B x)
    (hm : MidpointInvariant Ω B) :
    EuclideanMidpointRigidity.LocalMidpointInvariance Ω C := by
  apply EuclideanMidpointRigidity.localMidpointInvariance_of_pairs hΩ hC
  intro p hp r hr
  obtain ⟨δ,s,hδ,hs,hmid⟩ := hm p hp
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hΩ p hp
  let ρ := min r (min s e)
  have hρ : 0 < ρ := lt_min hr (lt_min hs he)
  have hrρ : ρ ≤ r := min_le_left _ _
  have hsρ : ρ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have heρ : ρ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  have hd : ContDiffAt ℝ 1 C p := (hC.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)
  obtain ⟨dp,hdp,sp⟩ := EuclideanMidpointRigidity.exists_arbitrarily_short_geodesic hd 1 ρ hρ
  obtain ⟨dm,hdm,sm⟩ := EuclideanMidpointRigidity.exists_arbitrarily_short_geodesic hd (-1) ρ hρ
  let ε := min δ (min dp dm)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hεp : ε ≤ dp := (min_le_right _ _).trans (min_le_left _ _)
  have hεm : ε ≤ dm := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,lt_min hδ (lt_min hdp hdm),?_⟩
  intro P Q hP hQ
  obtain ⟨γ,v,hγ⟩ := sp P Q (ball_subset_ball hεp hP) (ball_subset_ball hεp hQ)
  obtain ⟨η,w,hη⟩ := sm P Q (ball_subset_ball hεm hP) (ball_subset_ball hεm hQ)
  have hinside : ball p ρ ⊆ Ω := (ball_subset_ball heρ).trans hball
  have applied (g w : ℝ → Space d) (hg : ContinuousOn g UnitInterval)
      (hw : ContinuousOn w UnitInterval) (hgΩ : MapsTo g UnitInterval Ω) :
      ContinuousOn (fun t => B (g t) (w t) (w t)) UnitInterval :=
    ((hB.comp hg hgΩ).clm_apply hw).clm_apply hw
  obtain ⟨X,Xgeo,Xpos,Xvel⟩ := short_registered hγ hinside
    (fun g w hg hw hgΩ => (applied g w hg hw hgΩ).neg) (fun x hx u => by
    simp [EuclideanMidpointRigidity.K, agree x hx])
  obtain ⟨Y,Ygeo,Ypos,Yvel⟩ := short_registered (B := -B) hη hinside
    (fun g w hg hw hgΩ => by
      change ContinuousOn (fun t => -(-(B (g t) (w t) (w t)))) UnitInterval
      simpa only [neg_neg] using applied g w hg hw hgΩ) (fun x hx u => by
    simp [EuclideanMidpointRigidity.K, agree x hx])
  have hz : (0:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have ho : (1:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have hhalf : (1/2:ℝ) ∈ UnitInterval := by constructor <;> norm_num
  have Xz := (Xpos 0 hz).trans hγ.2.1
  have Xo := (Xpos 1 ho).trans hγ.2.2.1
  have Yz := (Ypos 0 hz).trans hη.2.1
  have Yo := (Ypos 1 ho).trans hη.2.2.1
  have hmid' := hmid X Y Xgeo Ygeo (Xz.symm ▸ ball_subset_ball hεδ hP)
    (Xz.trans Yz.symm) (Xo.trans Yo.symm)
    (by rw [Xvel 0 hz]; exact (hγ.2.2.2 0 hz).2.trans_le hsρ)
    (by rw [Yvel 0 hz]; exact (hη.2.2.2 0 hz).2.trans_le hsρ)
  refine ⟨γ,v,η,w,hγ.mono_radius hrρ,hη.mono_radius hrρ,?_⟩
  simpa only [Xpos _ hhalf, Ypos _ hhalf, Xz, Xo] using hmid'

end MidpointCatalogBridge
end
end

section

namespace EuclideanMidpointRigidity

variable {d : ℕ}

theorem norm_K_le_opNorm (c : Cubic d) (u v : (Space d)) :
    ‖K c u v‖ ≤ ‖c‖ * ‖u‖ * ‖v‖ :=
  ((c.val u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (c.val.le_opNorm u) (norm_nonneg v))

theorem norm_K_le (c : Cubic d) (u v : (Space d)) :
    ‖K c u v‖ ≤ 8 * ‖c‖ * ‖u‖ * ‖v‖ := by
  apply (norm_K_le_opNorm c u v).trans
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg u)) (norm_nonneg v)]

theorem K_diagonal_sub (c a : Cubic d) (v w : (Space d)) :
    K c v v - K a w w =
      K (c-a) v v + K a (v-w) v + K a w (v-w) := by
  simp [K, map_sub]

theorem norm_K_diagonal_sub_le (c a : Cubic d) (v w : (Space d)) :
    ‖K c v v - K a w w‖ ≤
      8 * ‖c-a‖ * ‖v‖ ^ 2 + 8 * ‖a‖ * (‖v‖ + ‖w‖) * ‖v-w‖ := by
  rw [K_diagonal_sub]
  calc
    _ ≤ ‖K (c-a) v v‖ + ‖K a (v-w) v‖ + ‖K a w (v-w)‖ := norm_add₃_le
    _ ≤ 8 * ‖c-a‖ * ‖v‖ * ‖v‖ + 8 * ‖a‖ * ‖v-w‖ * ‖v‖ +
        8 * ‖a‖ * ‖w‖ * ‖v-w‖ :=
      add_le_add (add_le_add (norm_K_le _ _ _) (norm_K_le _ _ _)) (norm_K_le _ _ _)
    _ = _ := by ring

end EuclideanMidpointRigidity
end

section

noncomputable section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem obstruction_neg (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    obstruction (-c) (-J) h = obstruction c J h := by
  simp [obstruction, K_neg_coeff, K_neg_right]

def fourthDirichlet (B₀ B₂ : (Space dim)) (t : ℝ) : (Space dim) :=
  (((t - 1 / 2) ^ 2 - 1 / 4) / 2) • B₀ +
    (((t - 1 / 2) ^ 4 - 1 / 16) / 12) • B₂

@[simp] theorem fourthDirichlet_zero (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ 0 = 0 := by
  norm_num [fourthDirichlet]

@[simp] theorem fourthDirichlet_one (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ 1 = 0 := by
  norm_num [fourthDirichlet]

theorem fourthDirichlet_midpoint (B₀ B₂ : (Space dim)) :
    fourthDirichlet B₀ B₂ (1 / 2) = -(1 / 8 : ℝ) • B₀ - (1 / 192 : ℝ) • B₂ := by
  norm_num [fourthDirichlet, sub_eq_add_neg, ← neg_smul]

theorem hasDerivAt_fourthDirichlet (B₀ B₂ : (Space dim)) (t : ℝ) :
    HasDerivAt (fourthDirichlet B₀ B₂)
      ((t - 1 / 2) • B₀ + ((t - 1 / 2) ^ 3 / 3) • B₂) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have h₂ : HasDerivAt (fun s : ℝ ↦ ((s - 1 / 2) ^ 2 - 1 / 4) / 2)
      (t - 1 / 2) t := by
    apply (((hs.pow 2).sub_const (1 / 4)).div_const 2).congr_deriv
    norm_num <;> ring
  have h₄ : HasDerivAt (fun s : ℝ ↦ ((s - 1 / 2) ^ 4 - 1 / 16) / 12)
      ((t - 1 / 2) ^ 3 / 3) t := by
    apply (((hs.pow 4).sub_const (1 / 16)).div_const 12).congr_deriv
    norm_num <;> ring
  exact (h₂.smul_const B₀).add (h₄.smul_const B₂)

theorem hasDerivAt_fourthDirichlet_velocity (B₀ B₂ : (Space dim)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) • B₀ + ((s - 1 / 2) ^ 3 / 3) • B₂)
      (B₀ + (t - 1 / 2) ^ 2 • B₂) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have h₀ : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) • B₀) B₀ t := by
    simpa only [one_smul] using hs.smul_const B₀
  have h₃ : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3)
      ((t - 1 / 2) ^ 2) t := by
    apply ((hs.pow 3).div_const 3).congr_deriv
    norm_num <;> ring
  exact h₀.add (h₃.smul_const B₂)

def fourthMidpointCoefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  (1 / 384 : ℝ) •
    (-4 • K c h (K c h (K c h h)) + 2 • K c (K c h h) (K c h h) +
      K H h h + obstruction c J h)

def cubicJetVector (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  2 • K c h (K c h h) - K (J h) h h

def fourthAccelerationZero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  (1 / 12 : ℝ) • K c h (cubicJetVector c J h) -
    (1 / 8 : ℝ) • K (J (K c h h)) h h

def fourthAccelerationTwo (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (Cubic dim)) (h : (Space dim)) : (Space dim) :=
  -K c h (cubicJetVector c J h) - K c (K c h h) (K c h h) +
    2 • K (J h) h (K c h h) + (1 / 2 : ℝ) • K (J (K c h h)) h h -
      (1 / 2 : ℝ) • K H h h

theorem fourthDirichlet_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (Cubic dim)) (h : (Space dim)) :
    fourthDirichlet (fourthAccelerationZero c J h)
      (fourthAccelerationTwo c J H h) (1 / 2) = fourthMidpointCoefficient c J H h := by
  rw [fourthDirichlet_midpoint]
  simp only [fourthAccelerationZero, fourthAccelerationTwo, fourthMidpointCoefficient,
    cubicJetVector, obstruction, sub_eq_add_neg, K, map_add, map_nsmul, map_neg]
  module

theorem fourthMidpointCoefficient_add_opposite (c : (Cubic dim))
    (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (Cubic dim)) (h : (Space dim)) :
    fourthMidpointCoefficient c J H h + fourthMidpointCoefficient (-c) (-J) (-H) h =
      (1 / 192 : ℝ) • obstruction c J h := by
  simp only [fourthMidpointCoefficient, K_neg_coeff, K_neg_left,
    K_neg_right, neg_neg, obstruction_neg]
  module

end EuclideanMidpointRigidity
end
end

section

noncomputable section
namespace EuclideanMidpointRigidity

abbrev SpatialHessian (dim : ℕ) := Space dim →L[ℝ] Space dim →L[ℝ] Cubic dim

variable {dim : ℕ}

def forceTail (c c₁ c₂ c₃ : (Cubic dim)) (v₁ v₂ v₃ v₄ : (Space dim)) (ε : ℝ) : (Space dim) :=
  let W₃ := v₃ + ε • v₄
  let W₂ := v₂ + ε • W₃
  let U := v₁ + ε • W₂
  2 • K c v₁ v₄ + 2 • K c v₂ W₃ + ε • K c W₃ W₃ +
    2 • K c₁ v₁ W₃ + K c₁ W₂ W₂ +
    2 • K c₂ v₁ W₂ + ε • K c₂ W₂ W₂ + K c₃ U U

theorem force_expansion (c c₁ c₂ c₃ : (Cubic dim)) (v₁ v₂ v₃ v₄ : (Space dim)) (ε : ℝ) :
    K (c + ε • c₁ + ε ^ 2 • c₂ + ε ^ 3 • c₃)
      (ε • v₁ + ε ^ 2 • v₂ + ε ^ 3 • v₃ + ε ^ 4 • v₄)
      (ε • v₁ + ε ^ 2 • v₂ + ε ^ 3 • v₃ + ε ^ 4 • v₄) =
    ε ^ 2 • K c v₁ v₁ +
      ε ^ 3 • (2 • K c v₁ v₂ + K c₁ v₁ v₁) +
      ε ^ 4 • (2 • K c v₁ v₃ + K c v₂ v₂ + 2 • K c₁ v₁ v₂ + K c₂ v₁ v₁) +
      ε ^ 5 • forceTail c c₁ c₂ c₃ v₁ v₂ v₃ v₄ ε := by
  simp only [forceTail, K_add_coeff, K_smul_coeff, K_add_left, K_add_right,
    K_smul_left, K_smul_right, K_symm]
  module

def coefficientTail (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (d₁ d₂ d₃ d₄ : (Space dim)) (ε : ℝ) : (Cubic dim) :=
  let D := d₂ + ε • d₃ + ε ^ 2 • d₄
  J (d₃ + ε • d₄) + (1 / 2 : ℝ) • (H d₁ D + H D d₁) +
    (ε / 2) • H D D

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in

theorem coefficient_expansion (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (d₁ d₂ d₃ d₄ : (Space dim)) (ε : ℝ) :
    let δ := ε • d₁ + ε ^ 2 • d₂ + ε ^ 3 • d₃ + ε ^ 4 • d₄
    c + J δ + (1 / 2 : ℝ) • H δ δ =
      c + ε • J d₁ + ε ^ 2 • (J d₂ + (1 / 2 : ℝ) • H d₁ d₁) +
        ε ^ 3 • coefficientTail J H d₁ d₂ d₃ d₄ ε := by
  simp only [coefficientTail, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply]
  module

def secondJet (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (1 / 8 - (1 / 2) * (t - 1 / 2) ^ 2 : ℝ) • K c h h

def thirdJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  ((t - 1 / 2) ^ 3 / 6 - (t - 1 / 2) / 24) • cubicJetVector c J h

def secondJetVelocity (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (-(t - 1 / 2)) • K c h h

def thirdJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) : (Space dim) :=
  ((t - 1 / 2) ^ 2 / 2 - 1 / 24) • cubicJetVector c J h

def fourthJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim)) : ℝ → (Space dim) :=
  fourthDirichlet (fourthAccelerationZero c J h) (fourthAccelerationTwo c J (H h h) h)

def fourthJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (t : ℝ) : (Space dim) :=
  (t - 1 / 2) • fourthAccelerationZero c J h +
    ((t - 1 / 2) ^ 3 / 3) • fourthAccelerationTwo c J (H h h) h

def approxDisplacement (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε • ((t - 1 / 2) • h) + ε ^ 2 • secondJet c h t +
    ε ^ 3 • thirdJet c J h t + ε ^ 4 • fourthJet c J H h t

def approxVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε • h + ε ^ 2 • secondJetVelocity c h t +
    ε ^ 3 • thirdJetVelocity c J h t + ε ^ 4 • fourthJetVelocity c J H h t

def approxAcceleration (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  ε ^ 2 • (-K c h h) + ε ^ 3 • ((t - 1 / 2) • cubicJetVector c J h) +
    ε ^ 4 • (fourthAccelerationZero c J h +
      (t - 1 / 2) ^ 2 • fourthAccelerationTwo c J (H h h) h)

@[simp] theorem secondJet_zero (c : (Cubic dim)) (h : (Space dim)) : secondJet c h 0 = 0 := by
  norm_num [secondJet]
@[simp] theorem secondJet_one (c : (Cubic dim)) (h : (Space dim)) : secondJet c h 1 = 0 := by
  norm_num [secondJet]
@[simp] theorem thirdJet_zero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    thirdJet c J h 0 = 0 := by norm_num [thirdJet]
@[simp] theorem thirdJet_one (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) :
    thirdJet c J h 1 = 0 := by norm_num [thirdJet]

@[simp] theorem approxDisplacement_zero (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε 0 = (-ε / 2) • h := by
  norm_num [approxDisplacement, fourthJet]
  module

@[simp] theorem approxDisplacement_one (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε 1 = (ε / 2) • h := by
  norm_num [approxDisplacement, fourthJet]
  module

theorem hasDerivAt_secondJet (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (secondJet c h) (secondJetVelocity c h t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ 1 / 8 - (1 / 2) * (s - 1 / 2) ^ 2)
      (-(t - 1 / 2)) t := by
    apply (((hs.pow 2).const_mul (1 / 2)).const_sub (1 / 8)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (K c h h)

theorem hasDerivAt_secondJetVelocity (c : (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (secondJetVelocity c h) (-K c h h) t := by
  have hs := (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
  change HasDerivAt (fun s ↦ secondJetVelocity c h s) _ t
  simpa [secondJetVelocity] using hs.neg.smul_const (K c h h)

theorem hasDerivAt_thirdJet (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (thirdJet c J h) (thirdJetVelocity c J h t) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 6 - (s - 1 / 2) / 24)
      ((t - 1 / 2) ^ 2 / 2 - 1 / 24) t := by
    apply (((hs.pow 3).div_const 6).sub (hs.div_const 24)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (cubicJetVector c J h)

theorem hasDerivAt_thirdJetVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    HasDerivAt (thirdJetVelocity c J h) ((t - 1 / 2) • cubicJetVector c J h) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ s - 1 / 2) 1 t :=
    (hasDerivAt_id' t).sub_const (1 / 2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2 / 2 - 1 / 24)
      (t - 1 / 2) t := by
    apply (((hs.pow 2).div_const 2).sub_const (1 / 24)).congr_deriv
    norm_num <;> ring
  exact hd.smul_const (cubicJetVector c J h)

theorem hasDerivAt_approxDisplacement (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε t : ℝ) :
    HasDerivAt (approxDisplacement c J H h ε) (approxVelocity c J H h ε t) t := by
  have h₁ := (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).smul_const h).const_smul ε
  have h₂ := (hasDerivAt_secondJet c h t).const_smul (ε ^ 2)
  have h₃ := (hasDerivAt_thirdJet c J h t).const_smul (ε ^ 3)
  have h₄ := (hasDerivAt_fourthDirichlet (fourthAccelerationZero c J h)
    (fourthAccelerationTwo c J (H h h) h) t).const_smul (ε ^ 4)
  change HasDerivAt (fun s ↦ approxDisplacement c J H h ε s) _ t
  simpa [approxDisplacement, approxVelocity, fourthJet, fourthJetVelocity] using
    ((h₁.fun_add h₂).fun_add h₃).fun_add h₄

theorem hasDerivAt_approxVelocity (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε t : ℝ) :
    HasDerivAt (approxVelocity c J H h ε) (approxAcceleration c J H h ε t) t := by
  have h₁ := hasDerivAt_const t (ε • h)
  have h₂ := (hasDerivAt_secondJetVelocity c h t).const_smul (ε ^ 2)
  have h₃ := (hasDerivAt_thirdJetVelocity c J h t).const_smul (ε ^ 3)
  have h₄ := (hasDerivAt_fourthDirichlet_velocity (fourthAccelerationZero c J h)
    (fourthAccelerationTwo c J (H h h) h) t).const_smul (ε ^ 4)
  change HasDerivAt (fun s ↦ approxVelocity c J H h ε s) _ t
  simpa [approxVelocity, approxAcceleration, fourthJetVelocity] using
    ((h₁.fun_add h₂).fun_add h₃).fun_add h₄

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem cubic_force_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (h : (Space dim)) (t : ℝ) :
    2 • K c h (secondJetVelocity c h t) + K (J ((t - 1 / 2) • h)) h h =
      -((t - 1 / 2) • cubicJetVector c J h) := by
  simp [secondJetVelocity, cubicJetVector, sub_eq_add_neg, K]
  module

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem quartic_force_coefficient (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (t : ℝ) :
    2 • K c h (thirdJetVelocity c J h t) +
      K c (secondJetVelocity c h t) (secondJetVelocity c h t) +
      2 • K (J ((t - 1 / 2) • h)) h (secondJetVelocity c h t) +
      K (J (secondJet c h t) + (1 / 2 : ℝ) • H ((t - 1 / 2) • h) ((t - 1 / 2) • h)) h h =
      -(fourthAccelerationZero c J h +
        (t - 1 / 2) ^ 2 • fourthAccelerationTwo c J (H h h) h) := by
  letI : AddMonoid (Cubic dim) := (cubicSubspace dim).addCommMonoid.toAddMonoid
  simp only [secondJetVelocity, thirdJetVelocity, secondJet, fourthAccelerationZero,
    fourthAccelerationTwo, cubicJetVector, sub_eq_add_neg, ← Nat.cast_smul_eq_nsmul ℝ,
    map_smul, ContinuousLinearMap.smul_apply, K_add_coeff, K_neg_coeff, K_smul_coeff,
    K_add_left, K_add_right, K_neg_left, K_neg_right, K_smul_left, K_smul_right]
  module

def approxResidualTail (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  forceTail c (J ((t - 1 / 2) • h))
    (J (secondJet c h t) + (1 / 2 : ℝ) • H ((t - 1 / 2) • h) ((t - 1 / 2) • h))
    (coefficientTail J H ((t - 1 / 2) • h) (secondJet c h t)
      (thirdJet c J h t) (fourthJet c J H h t) ε)
    h (secondJetVelocity c h t) (thirdJetVelocity c J h t) (fourthJetVelocity c J H h t) ε

theorem approx_residual_exact (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    let δ := approxDisplacement c J H h ε t
    approxAcceleration c J H h ε t +
      K (c + J δ + (1 / 2 : ℝ) • H δ δ)
        (approxVelocity c J H h ε t) (approxVelocity c J H h ε t) =
      ε ^ 5 • approxResidualTail c J H h ε t := by
  dsimp only
  unfold approxDisplacement approxVelocity
  rw [coefficient_expansion, force_expansion, cubic_force_coefficient, quartic_force_coefficient]
  unfold approxAcceleration approxResidualTail
  module

def approxDisplacementScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  (t - 1 / 2) • h + ε • secondJet c h t +
    ε ^ 2 • thirdJet c J h t + ε ^ 3 • fourthJet c J H h t

def approxVelocityScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) : (Space dim) :=
  h + ε • secondJetVelocity c h t +
    ε ^ 2 • thirdJetVelocity c J h t + ε ^ 3 • fourthJetVelocity c J H h t

theorem approxDisplacement_factor (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    approxDisplacement c J H h ε t = ε • approxDisplacementScaled c J H h ε t := by
  unfold approxDisplacement approxDisplacementScaled
  module

theorem approxVelocity_factor (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim))
    (h : (Space dim)) (ε t : ℝ) :
    approxVelocity c J H h ε t = ε • approxVelocityScaled c J H h ε t := by
  unfold approxVelocity approxVelocityScaled
  module

theorem continuous_approxDisplacementScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxDisplacementScaled c J H h p.1 p.2) := by
  unfold approxDisplacementScaled secondJet thirdJet fourthJet fourthDirichlet
  fun_prop

theorem continuous_approxVelocityScaled (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxVelocityScaled c J H h p.1 p.2) := by
  unfold approxVelocityScaled secondJetVelocity thirdJetVelocity fourthJetVelocity
  fun_prop

theorem continuous_K_family {X : Type*} [TopologicalSpace X]
    {c : X → (Cubic dim)} {u v : X → (Space dim)} (hc : Continuous c) (hu : Continuous u)
    (hv : Continuous v) : Continuous (fun x ↦ K (c x) (u x) (v x)) := by
  exact ((continuous_subtype_val.comp hc).clm_apply hu).clm_apply hv

theorem continuous_approxResidualTail (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) :
    Continuous (fun p : ℝ × ℝ ↦ approxResidualTail c J H h p.1 p.2) := by
  let D₁ (p : ℝ × ℝ) : (Space dim) := (p.2 - 1 / 2) • h
  let D₂ (p : ℝ × ℝ) : (Space dim) := secondJet c h p.2
  let D₃ (p : ℝ × ℝ) : (Space dim) := thirdJet c J h p.2
  let D₄ (p : ℝ × ℝ) : (Space dim) := fourthJet c J H h p.2
  have hD₁ : Continuous D₁ := by unfold D₁; fun_prop
  have hD₂ : Continuous D₂ := by unfold D₂ secondJet; fun_prop
  have hD₃ : Continuous D₃ := by unfold D₃ thirdJet; fun_prop
  have hD₄ : Continuous D₄ := by unfold D₄ fourthJet fourthDirichlet; fun_prop
  let V₂ (p : ℝ × ℝ) : (Space dim) := secondJetVelocity c h p.2
  let V₃ (p : ℝ × ℝ) : (Space dim) := thirdJetVelocity c J h p.2
  let V₄ (p : ℝ × ℝ) : (Space dim) := fourthJetVelocity c J H h p.2
  have hV₂ : Continuous V₂ := by unfold V₂ secondJetVelocity; fun_prop
  have hV₃ : Continuous V₃ := by unfold V₃ thirdJetVelocity; fun_prop
  have hV₄ : Continuous V₄ := by unfold V₄ fourthJetVelocity; fun_prop
  have hε : Continuous (fun p : ℝ × ℝ ↦ p.1) := continuous_fst
  have hH {f g : ℝ × ℝ → (Space dim)} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p ↦ H (f p) (g p)) := (H.continuous.comp hf).clm_apply hg
  let D (p : ℝ × ℝ) : (Space dim) := D₂ p + p.1 • D₃ p + p.1 ^ 2 • D₄ p
  have hD : Continuous D := (hD₂.add (hε.smul hD₃)).add ((hε.pow 2).smul hD₄)
  let C₁ (p : ℝ × ℝ) : (Cubic dim) := J (D₁ p)
  let C₂ (p : ℝ × ℝ) : (Cubic dim) := J (D₂ p) + (1 / 2 : ℝ) • H (D₁ p) (D₁ p)
  let C₃ (p : ℝ × ℝ) : (Cubic dim) := coefficientTail J H (D₁ p) (D₂ p) (D₃ p) (D₄ p) p.1
  have hC₁ : Continuous C₁ := J.continuous.comp hD₁
  have hC₂ : Continuous C₂ :=
    (J.continuous.comp hD₂).add ((hH hD₁ hD₁).const_smul (1 / 2 : ℝ))
  have hhalf : Continuous (fun p : ℝ × ℝ ↦ p.1 / 2) := by fun_prop
  have hC₃ : Continuous C₃ :=
    ((J.continuous.comp (hD₃.add (hε.smul hD₄))).add
      (((hH hD₁ hD).add (hH hD hD₁)).const_smul (1 / 2 : ℝ))).add
      (hhalf.smul (hH hD hD))
  let W₃ (p : ℝ × ℝ) : (Space dim) := V₃ p + p.1 • V₄ p
  let W₂ (p : ℝ × ℝ) : (Space dim) := V₂ p + p.1 • W₃ p
  let U (p : ℝ × ℝ) : (Space dim) := h + p.1 • W₂ p
  have hW₃ : Continuous W₃ := hV₃.add (hε.smul hV₄)
  have hW₂ : Continuous W₂ := hV₂.add (hε.smul hW₃)
  have hh : Continuous (fun _ : ℝ × ℝ ↦ h) := continuous_const
  have hc : Continuous (fun _ : ℝ × ℝ ↦ c) := continuous_const
  have hU : Continuous U := hh.add (hε.smul hW₂)
  have a₁ := (continuous_K_family hc hh hV₄).const_smul (2 : ℕ)
  have a₂ := (continuous_K_family hc hV₂ hW₃).const_smul (2 : ℕ)
  have a₃ := hε.smul (continuous_K_family hc hW₃ hW₃)
  have a₄ := (continuous_K_family hC₁ hh hW₃).const_smul (2 : ℕ)
  have a₅ := continuous_K_family hC₁ hW₂ hW₂
  have a₆ := (continuous_K_family hC₂ hh hW₂).const_smul (2 : ℕ)
  have a₇ := hε.smul (continuous_K_family hC₂ hW₂ hW₂)
  have a₈ := continuous_K_family hC₃ hU hU
  exact ((((((a₁.add a₂).add a₃).add a₄).add a₅).add a₆).add a₇).add a₈

theorem approx_uniform_bounds (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ R : ℝ, 0 ≤ R ∧
      ∀ ε t : ℝ, |ε| ≤ 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        ‖approxDisplacement c J H h ε t‖ ≤ B * |ε| ∧
        ‖approxVelocity c J H h ε t‖ ≤ B * |ε| ∧
        ‖approxResidualTail c J H h ε t‖ ≤ R := by
  let S : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxDisplacementScaled c J H h).continuousOn
  obtain ⟨V, hV⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxVelocityScaled c J H h).continuousOn
  obtain ⟨T, hT⟩ := hS.exists_bound_of_continuousOn
    (continuous_approxResidualTail c J H h).continuousOn
  let B := max 1 (max D V)
  have hDB : D ≤ B := (le_max_left D V).trans (le_max_right 1 (max D V))
  have hVB : V ≤ B := (le_max_right D V).trans (le_max_right 1 (max D V))
  refine ⟨B, le_max_left _ _, max 0 T, le_max_left _ _, ?_⟩
  intro ε t hε ht
  have hp : (ε,t) ∈ S := ⟨abs_le.mp hε, ht⟩
  refine ⟨?_, ?_, (hT (ε,t) hp).trans (le_max_right _ _)⟩
  · rw [approxDisplacement_factor, norm_smul, Real.norm_eq_abs]
    calc
      |ε| * ‖approxDisplacementScaled c J H h ε t‖ ≤ |ε| * B :=
        mul_le_mul_of_nonneg_left ((hD (ε,t) hp).trans hDB) (abs_nonneg ε)
      _ = B * |ε| := mul_comm _ _
  · rw [approxVelocity_factor, norm_smul, Real.norm_eq_abs]
    calc
      |ε| * ‖approxVelocityScaled c J H h ε t‖ ≤ |ε| * B :=
        mul_le_mul_of_nonneg_left ((hV (ε,t) hp).trans hVB) (abs_nonneg ε)
      _ = B * |ε| := mul_comm _ _

theorem approxDisplacement_midpoint (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε (1 / 2) =
      (ε ^ 2 / 8) • K c h h + ε ^ 4 • fourthMidpointCoefficient c J (H h h) h := by
  simp only [approxDisplacement, secondJet, thirdJet, fourthJet,
    fourthDirichlet_coefficient]
  norm_num
  module

theorem approxDisplacement_add_opposite_midpoint (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim))
    (H : (SpatialHessian dim)) (h : (Space dim)) (ε : ℝ) :
    approxDisplacement c J H h ε (1 / 2) +
      approxDisplacement (-c) (-J) (-H) h ε (1 / 2) =
      (ε ^ 4 / 192) • obstruction c J h := by
  have hk : K (-c) h h = -K c h h := by
    exact K_neg_coeff c h h
  rw [approxDisplacement_midpoint, approxDisplacement_midpoint]
  simp only [ContinuousLinearMap.neg_apply, hk]
  calc
    (ε ^ 2 / 8) • K c h h + ε ^ 4 • fourthMidpointCoefficient c J (H h h) h +
        ((ε ^ 2 / 8) • -K c h h + ε ^ 4 • fourthMidpointCoefficient (-c) (-J) (-(H h h)) h) =
      ε ^ 4 • (fourthMidpointCoefficient c J (H h h) h +
        fourthMidpointCoefficient (-c) (-J) (-(H h h)) h) := by module
    _ = _ := by
      rw [fourthMidpointCoefficient_add_opposite]
      module

end EuclideanMidpointRigidity
end
end

section

open Set Filter
open scoped Topology

namespace EuclideanMidpointRigidity

set_option maxHeartbeats 800000 in
theorem second_order_line_remainder {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x v a : ℝ → V} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t - a 0‖ ≤ M) :
    ‖x 1 - x 0 - v 0 - (1 / 2 : ℝ) • a 0‖ ≤ M := by
  let vErr : ℝ → V := fun t ↦ v t - t • a 0
  have hvErr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt vErr (a t - a 0) t := by
    simpa only [vErr, one_smul] using
      (hv t ht).fun_sub ((hasDerivAt_id' t).smul_const (a 0))
  have hvBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖vErr t - vErr 0‖ ≤ M := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hvErr s hs).hasDerivWithinAt)
      (fun s hs ↦ ha s (Ico_subset_Icc_self hs)) t ht
    exact h.trans (by simpa only [sub_zero] using mul_le_of_le_one_right hM ht.2)
  let xErr : ℝ → V := fun t ↦ x t - t • v 0 - (t ^ 2 / 2) • a 0
  have hxErr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt xErr (vErr t - vErr 0) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      apply (((hasDerivAt_id' t).pow 2).div_const 2).congr_deriv
      norm_num <;> ring
    apply (((hx t ht).fun_sub ((hasDerivAt_id' t).smul_const (v 0))).fun_sub
      (hp.smul_const (a 0))).congr_deriv
    simp only [vErr, one_smul, zero_smul, sub_zero]
    abel
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs ↦ (hxErr s hs).hasDerivWithinAt)
    (fun s hs ↦ hvBound s (Ico_subset_Icc_self hs))
  simpa [xErr, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h

set_option maxHeartbeats 800000 in
theorem second_order_spatial_remainder {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {J : U → U →L[ℝ] V} {H : U → U →L[ℝ] U →L[ℝ] V}
    {S : Set U} {p d : U} {η : ℝ} (hη : 0 ≤ η)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, p + t • d ∈ S)
    (hf : ∀ y ∈ S, HasFDerivAt f (J y) y)
    (hJ : ∀ y ∈ S, HasFDerivAt J (H y) y)
    (hH : ∀ y ∈ S, ‖H y - H p‖ ≤ η) :
    ‖f (p + d) - f p - J p d - (1 / 2 : ℝ) • H p d d‖ ≤ η * ‖d‖ ^ 2 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ p + s • d) d t := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const t p).fun_add ((hasDerivAt_id' t).smul_const d)
  have hfline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ f (p + s • d)) (J (p + t • d) d) t :=
    (hf _ (hseg t ht)).comp_hasDerivAt t (hline t)
  have hJline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ J (p + s • d) d) (H (p + t • d) d d) t := by
    apply (((hJ _ (hseg t ht)).comp_hasDerivAt t (hline t)).clm_apply
      (hasDerivAt_const t d)).congr_deriv
    simp only [Function.comp_apply, map_zero, add_zero]
  have hvar (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖H (p + t • d) d d - H (p + (0 : ℝ) • d) d d‖ ≤ η * ‖d‖ ^ 2 := by
    simp only [zero_smul, add_zero]
    calc
      ‖H (p + t • d) d d - H p d d‖ = ‖((H (p + t • d) - H p) d) d‖ := by rfl
      _ ≤ ‖(H (p + t • d) - H p) d‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖H (p + t • d) - H p‖ * ‖d‖) * ‖d‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (η * ‖d‖) * ‖d‖ := by
        gcongr
        exact hH _ (hseg t ht)
      _ = η * ‖d‖ ^ 2 := by ring
  have h := second_order_line_remainder (mul_nonneg hη (sq_nonneg ‖d‖))
    hfline hJline hvar
  simpa using h

set_option maxHeartbeats 800000 in
theorem exists_second_order_spatial_remainder {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V} {Ω : Set U} {p : U}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), Metric.ball p r ⊆ Ω ∧ ∀ d : U, ‖d‖ < r →
      ‖f (p + d) - f p - fderiv ℝ f p d -
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p d d‖ ≤ η * ‖d‖ ^ 2 := by
  have hJ : ContDiffOn ℝ 1 (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have hHc : ContinuousAt (fderiv ℝ (fderiv ℝ f)) p :=
    (hJ.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).continuousAt (hΩ.mem_nhds hp)
  have hsmall : ∀ᶠ y in nhds p,
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) p‖ < η := by
    have h : ∀ᶠ y in nhds p, fderiv ℝ (fderiv ℝ f) y ∈
        Metric.ball (fderiv ℝ (fderiv ℝ f) p) η :=
      hHc.eventually (Metric.ball_mem_nhds (fderiv ℝ (fderiv ℝ f) p) hη)
    filter_upwards [h] with y hy
    rw [Metric.mem_ball] at hy
    rw [← dist_eq_norm (fderiv ℝ (fderiv ℝ f) y) (fderiv ℝ (fderiv ℝ f) p)]
    exact hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hsmall.and (hΩ.mem_nhds hp))
  refine ⟨r, hr, fun y hy ↦ (hball hy).2, ?_⟩
  intro d hd
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + t • d ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt hd
  exact second_order_spatial_remainder hη.le hseg
    (fun y hy ↦ ((hf.contDiffAt (hΩ.mem_nhds (hball hy).2)).differentiableAt
      (by norm_num)).hasFDerivAt)
    (fun y hy ↦ ((hJ.contDiffAt (hΩ.mem_nhds (hball hy).2)).differentiableAt
      (by norm_num)).hasFDerivAt)
    (fun y hy ↦ (hball hy).1.le)

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem dirichlet_stability (x v a : ℝ → V) (R Lx Lv : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (hx0 : x 0 = 0) (hx1 : x 1 = 0)
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) (hsmall : Lx + Lv < 1)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1, ‖a t‖ ≤ R + Lx * ‖x t‖ + Lv * ‖v t‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t‖ ≤ R / (1-Lx-Lv) ∧ ‖v t‖ ≤ R / (1-Lx-Lv) := by
  have hxc : ContinuousOn x (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hx s hs).continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) (hxc.norm.sup hvc.norm)
  let M := max ‖x s‖ ‖v s‖
  have hxM : ∀ u ∈ Icc (0 : ℝ) 1, ‖x u‖ ≤ M :=
    fun u hu ↦ (le_max_left _ _).trans (hmax hu)
  have hvM : ∀ u ∈ Icc (0 : ℝ) 1, ‖v u‖ ≤ M :=
    fun u hu ↦ (le_max_right _ _).trans (hmax hu)
  have haM : ∀ u ∈ Icc (0 : ℝ) 1, ‖a u‖ ≤ R + Lx * M + Lv * M := by
    intro u hu
    have h1 := mul_le_mul_of_nonneg_left (hxM u hu) hLx
    have h2 := mul_le_mul_of_nonneg_left (hvM u hu) hLv
    linarith [hres u hu]
  have hMx : ‖x s‖ ≤ R + Lx * M + Lv * M :=
    dirichlet_position_bound x v a _ hx hv haM hx0 hx1 s hs
  have hMv : ‖v s‖ ≤ R + Lx * M + Lv * M :=
    dirichlet_velocity_bound x v a _ hx hv haM hx0 hx1 s hs
  have hMM : M ≤ R + Lx * M + Lv * M := max_le hMx hMv
  have hd : 0 < 1-Lx-Lv := by linarith
  have hfinal : M ≤ R / (1-Lx-Lv) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith
  exact ⟨(hxM t ht).trans hfinal, (hvM t ht).trans hfinal⟩

theorem bvp_stability (x v a y w b : ℝ → V) (R Lx Lv : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (a t) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (w t) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (b t) t)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (hLx : 0 ≤ Lx) (hLv : 0 ≤ Lv) (hsmall : Lx + Lv < 1)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖a t - b t‖ ≤ R + Lx * ‖x t - y t‖ + Lv * ‖v t - w t‖)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t - y t‖ ≤ R / (1-Lx-Lv) ∧ ‖v t - w t‖ ≤ R / (1-Lx-Lv) := by
  exact dirichlet_stability (fun s ↦ x s - y s) (fun s ↦ v s - w s)
    (fun s ↦ a s - b s) R Lx Lv
    (fun s hs ↦ (hx s hs).fun_sub (hy s hs))
    (fun s hs ↦ (hv s hs).fun_sub (hw s hs))
    (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1) hLx hLv hsmall hres t ht

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set

theorem force_difference_bound (C : (Space dim) → (Cubic dim)) (S : Set (Space dim)) (M L r : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hbound : ∀ x ∈ S, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖C x - C y‖ ≤ L * ‖x-y‖)
    {x y v w : (Space dim)} (hx : x ∈ S) (hy : y ∈ S) (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖K (C x) v v - K (C y) w w‖ ≤
      (8 * L * r ^ 2) * ‖x-y‖ + (16 * M * r) * ‖v-w‖ := by
  calc
    ‖K (C x) v v - K (C y) w w‖ ≤
        8 * ‖C x-C y‖ * ‖v‖ ^ 2 + 8 * ‖C y‖ * (‖v‖+‖w‖) * ‖v-w‖ :=
      norm_K_diagonal_sub_le _ _ _ _
    _ ≤ 8 * (L * ‖x-y‖) * r ^ 2 + 8 * M * (r+r) * ‖v-w‖ := by
      gcongr
      · exact hLip x hx y hy
      · exact hbound y hy
    _ = _ := by ring

theorem geodesic_polynomial_comparison
    (C : (Space dim) → (Cubic dim)) (S : Set (Space dim)) (M L r R : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hbound : ∀ x ∈ S, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ S, ∀ y ∈ S, ‖C x-C y‖ ≤ L * ‖x-y‖)
    (hsmall : 8 * L * r ^ 2 + 16 * M * r < 1)
    (x v y w b : ℝ → (Space dim))
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt v (-K (C (x t)) (v t) (v t)) t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (w t) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (b t) t)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (hxS : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ S)
    (hyS : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ S)
    (hvsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ r)
    (hwsmall : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ r)
    (hres : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t + K (C (y t)) (w t) (w t)‖ ≤ R)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x t-y t‖ ≤ R / (1-8*L*r^2-16*M*r) ∧
      ‖v t-w t‖ ≤ R / (1-8*L*r^2-16*M*r) := by
  apply bvp_stability x v (fun s ↦ -K (C (x s)) (v s) (v s)) y w b
    R (8*L*r^2) (16*M*r) hx hv hy hw h0 h1
    (by positivity) (by positivity) hsmall _ t ht
  intro s hs
  have hforce := force_difference_bound C S M L r hM hL hr hbound hLip
    (hxS s hs) (hyS s hs) (hvsmall s hs) (hwsmall s hs)
  calc
    ‖-K (C (x s)) (v s) (v s) - b s‖ =
        ‖-(K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)) -
          (b s + K (C (y s)) (w s) (w s))‖ := by congr 1; module
    _ ≤ ‖K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)‖ +
        ‖b s + K (C (y s)) (w s) (w s)‖ := by
      simpa only [norm_neg] using norm_sub_le
        (-(K (C (x s)) (v s) (v s) - K (C (y s)) (w s) (w s)))
        (b s + K (C (y s)) (w s) (w s))
    _ ≤ R + (8*L*r^2)*‖x s-y s‖ + (16*M*r)*‖v s-w s‖ := by
      linarith [hres s hs]

theorem force_taylor_error_bound (c d : (Cubic dim)) (x v : (Space dim)) (η B ε : ℝ)
    (hη : 0 ≤ η) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hcoeff : ‖c-d‖ ≤ η * ‖x‖ ^ 2)
    (hx : ‖x‖ ≤ B * ε) (hv : ‖v‖ ≤ B * ε) :
    ‖K c v v - K d v v‖ ≤ 8 * η * B ^ 4 * ε ^ 4 := by
  have he : K c v v - K d v v = K (c-d) v v := by
    exact (K_sub_coeff c d v v).symm
  rw [he]
  calc
    ‖K (c-d) v v‖ ≤ 8 * ‖c-d‖ * ‖v‖ * ‖v‖ := norm_K_le _ _ _
    _ ≤ 8 * (η * (B*ε) ^ 2) * (B*ε) * (B*ε) := by
      gcongr
      exact hcoeff.trans (by gcongr)
    _ = _ := by ring

end EuclideanMidpointRigidity
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set

theorem approx_actual_residual_bound (C : (Space dim) → (Cubic dim)) (p : (Space dim))
    (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (η B T ε t : ℝ) (hη : 0 ≤ η) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hd : ‖approxDisplacement c J H h ε t‖ ≤ B*ε)
    (hv : ‖approxVelocity c J H h ε t‖ ≤ B*ε)
    (htail : ‖approxResidualTail c J H h ε t‖ ≤ T)
    (hcoeff : let d := approxDisplacement c J H h ε t
      ‖C (p+d) - c - J d - (1/2 : ℝ) • H d d‖ ≤ η * ‖d‖ ^ 2) :
    ‖approxAcceleration c J H h ε t +
      K (C (p + approxDisplacement c J H h ε t))
        (approxVelocity c J H h ε t) (approxVelocity c J H h ε t)‖ ≤
      (8*η*B^4+T*ε)*ε^4 := by
  let d := approxDisplacement c J H h ε t
  let v := approxVelocity c J H h ε t
  let a := approxAcceleration c J H h ε t
  let cTaylor := c + J d + (1/2 : ℝ) • H d d
  have hcoeff' : ‖C (p+d)-cTaylor‖ ≤ η * ‖d‖^2 := by
    convert! hcoeff using 1 <;> congr 1 <;> dsimp [cTaylor] <;> module
  have hforce := force_taylor_error_bound (C (p+d)) cTaylor d v η B ε
    hη hB hε hcoeff' hd hv
  have hpoly : a + K cTaylor v v = ε^5 • approxResidualTail c J H h ε t :=
    approx_residual_exact c J H h ε t
  change ‖a + K (C (p+d)) v v‖ ≤ _
  calc
    ‖a + K (C (p+d)) v v‖ = ‖(a+K cTaylor v v) +
        (K (C (p+d)) v v-K cTaylor v v)‖ := by congr 1; module
    _ ≤ ‖a+K cTaylor v v‖ + ‖K (C (p+d)) v v-K cTaylor v v‖ := norm_add_le _ _
    _ ≤ T*ε^5 + 8*η*B^4*ε^4 := by
      apply add_le_add _ hforce
      rw [hpoly, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε 5)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left htail (pow_nonneg hε 5)
    _ = _ := by ring

theorem short_geodesic_approximation
    (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (r M L η B T ε ρ : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hr : 0 < r) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hbound : ∀ x ∈ Metric.ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2)
    (hcoeff : ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2)
    (hsize : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖approxDisplacement c J H h ε t‖ ≤ B*ε ∧
      ‖approxVelocity c J H h ε t‖ ≤ B*ε ∧
      ‖approxResidualTail c J H h ε t‖ ≤ T)
    (hεr : B*ε < r) (hερ : B*ε < ρ)
    (γ v : ℝ → (Space dim))
    (hγ : IsShortGeodesic C 1 p r (p-(ε/2)•h) (p+(ε/2)•h) γ v) :
    ‖γ (1/2) - (p+approxDisplacement c J H h ε (1/2))‖ ≤
      2*(8*η*B^4+T*ε)*ε^4 := by
  let y : ℝ → (Space dim) := fun t ↦ p+approxDisplacement c J H h ε t
  let w := approxVelocity c J H h ε
  let b := approxAcceleration c J H h ε
  have hy (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt y (w t) t := by
    simpa only [y,w,zero_add] using
      (hasDerivAt_const t p).fun_add (hasDerivAt_approxDisplacement c J H h ε t)
  have hw (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt w (b t) t :=
    hasDerivAt_approxVelocity c J H h ε t
  have hyS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : y t ∈ Metric.ball p r := by
    change ‖p+approxDisplacement c J H h ε t-p‖ < r
    simpa only [add_sub_cancel_left] using ((hsize t ht).1.trans_lt hεr)
  have hres (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖b t+K (C (y t)) (w t) (w t)‖ ≤ (8*η*B^4+T*ε)*ε^4 :=
    approx_actual_residual_bound C p c J H h η B T ε t hη hB hε
      (hsize t ht).1 (hsize t ht).2.1 (hsize t ht).2.2
      (hcoeff _ ((hsize t ht).1.trans_lt hερ))
  have hcmp := geodesic_polynomial_comparison C (Metric.ball p r) M L r
    ((8*η*B^4+T*ε)*ε^4) hM hL hr.le hbound hLip (by linarith)
    γ v y w b hγ.1.1 (by simpa using hγ.1.2) hy hw
    (by simpa [y, approxDisplacement_zero, sub_eq_add_neg, neg_div, neg_smul] using hγ.2.1)
    (by simpa [y, approxDisplacement_one] using hγ.2.2.1)
    (fun t ht ↦ hγ.2.2.2 t ht |>.1) hyS
    (fun t ht ↦ (hγ.2.2.2 t ht).2.le)
    (fun t ht ↦ (hsize t ht).2.1.trans hεr.le) hres (1/2) (by norm_num)
  have hden : 0 < 1-8*L*r^2-16*M*r := by linarith
  have hR : 0 ≤ (8*η*B^4+T*ε)*ε^4 := by positivity
  refine hcmp.1.trans ?_
  apply (div_le_iff₀ hden).mpr
  nlinarith

theorem exists_short_geodesic_approximation
    (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (c : (Cubic dim)) (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) (h : (Space dim))
    (r M L : ℝ) (hr : 0 < r) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ x ∈ Metric.ball p r, ‖C x‖ ≤ M)
    (hLip : ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      ‖C x-C y‖ ≤ L*‖x-y‖)
    (hsmall : 8*L*r^2+16*M*r < 1/2)
    (hTaylor : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < δ → ∀ γ v : ℝ → (Space dim),
      IsShortGeodesic C 1 p r (p-(ε/2)•h) (p+(ε/2)•h) γ v →
      ‖γ (1/2) - (p+approxDisplacement c J H h ε (1/2))‖ ≤ κ*ε^4 := by
  obtain ⟨B,hB,T,hT,hsize⟩ := approx_uniform_bounds c J H h
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let η := κ / (32*B^4)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨ρ,hρ,hcoeff⟩ := hTaylor η hη
  let δ := min 1 (min (r/B) (min (ρ/B) (κ/(4*(T+1)))))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro ε hε hεδ γ v hγ
  have hε1 : ε < 1 := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hεr : ε < r/B := lt_of_lt_of_le hεδ
    ((min_le_left _ _).trans' (min_le_right _ _))
  have hερ : ε < ρ/B := lt_of_lt_of_le hεδ
    ((min_le_left _ _).trans' ((min_le_right _ _).trans' (min_le_right _ _)))
  have hεT : ε < κ/(4*(T+1)) := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans' ((min_le_right _ _).trans' (min_le_right _ _)))
  have hBr : B*ε < r := by nlinarith [(lt_div_iff₀ hBpos).mp hεr]
  have hBρ : B*ε < ρ := by nlinarith [(lt_div_iff₀ hBpos).mp hερ]
  have hεabs : |ε| ≤ 1 := by simpa only [abs_of_nonneg hε] using hε1.le
  have hsizeε : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖approxDisplacement c J H h ε t‖ ≤ B*ε ∧
      ‖approxVelocity c J H h ε t‖ ≤ B*ε ∧
      ‖approxResidualTail c J H h ε t‖ ≤ T := by
    intro t ht
    simpa only [abs_of_nonneg hε] using (hsize ε t hεabs ht)
  have happrox := short_geodesic_approximation C p c J H h r M L η B T ε ρ
    hM hL hr hη.le hBpos.le hT hε hbound hLip hsmall hcoeff
    hsizeε
    hBr hBρ γ v hγ
  have hηeq : 16*η*B^4 = κ/2 := by
    dsimp [η]
    field_simp [ne_of_gt hBpos]
    ring
  have hTε : 4*T*ε ≤ κ := by
    have := (lt_div_iff₀ (show 0 < 4*(T+1) by positivity)).mp hεT
    nlinarith
  refine happrox.trans ?_
  have hc : 2*(8*η*B^4+T*ε) ≤ κ := by nlinarith
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg hε 4)

end EuclideanMidpointRigidity
end
end

section

open Set Metric
open scoped ContDiff

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem local_coefficient_bounds {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ball p r ⊆ Ω ∧
      (∀ x ∈ ball p r, ‖C x‖ ≤ M) ∧
      (∀ x ∈ ball p r, ∀ y ∈ ball p r, ‖C x - C y‖ ≤ L * ‖x-y‖) ∧
      8 * L * r^2 + 16 * M * r < 1/2 := by
  have hc : ContDiffAt ℝ 1 C p :=
    ((hC p hp).contDiffAt (hΩ.mem_nhds hp)).of_le (by norm_num)
  obtain ⟨L,U,hU,hLip⟩ := hc.exists_lipschitzOnWith
  obtain ⟨e,he,heU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hΩ.mem_nhds hp))
  let M : ℝ := ‖C p‖ + L
  have hM : 0 ≤ M := add_nonneg (norm_nonneg _) L.coe_nonneg
  have hs : 0 < (L : ℝ) + M + 1 := by positivity
  let r := min e (min 1 ((64*((L : ℝ)+M+1))⁻¹))
  have hr : 0 < r := lt_min he (lt_min (by norm_num) (inv_pos.mpr (by positivity)))
  have hre : r ≤ e := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hri : r ≤ (64*((L : ℝ)+M+1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : ball p r ⊆ U ∩ Ω := fun x hx => heU (ball_subset_ball hre hx)
  refine ⟨r,hr,M,hM,L,L.coe_nonneg,fun x hx => (hsub hx).2,?_,?_,?_⟩
  · intro x hx
    have hpU : p ∈ U := (heU (mem_ball_self he)).1
    have hb := hLip.norm_sub_le (hsub hx).1 hpU
    have hd : ‖x-p‖ ≤ 1 := (mem_ball.mp hx).le.trans hr1
    calc
      ‖C x‖ ≤ ‖C x-C p‖+‖C p‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ)*‖x-p‖+‖C p‖ := add_le_add hb le_rfl
      _ ≤ M := by dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left hd L.coe_nonneg]
  · intro x hx y hy
    exact hLip.norm_sub_le (hsub hx).1 (hsub hy).1
  · have hi : r * (64*((L : ℝ)+M+1)) ≤ 1 := by
      rw [inv_eq_one_div] at hri
      exact (le_div_iff₀ (by positivity)).mp hri
    have hrs : r^2 ≤ r := by nlinarith
    have hLr := mul_le_mul_of_nonneg_left hrs L.coe_nonneg
    have hL0 := mul_nonneg L.coe_nonneg hr.le
    nlinarith

end EuclideanMidpointRigidity
end

section

namespace EuclideanMidpointRigidity

variable {dim : ℕ}

theorem neg_coeff_taylor_remainder (C : (Space dim) → (Cubic dim)) (p d : (Space dim)) (c : (Cubic dim))
    (J : (Space dim) →L[ℝ] (Cubic dim)) (H : (SpatialHessian dim)) :
    ‖(-C) (p+d) - (-c) - (-J) d - (1 / 2 : ℝ) • (-H) d d‖ =
      ‖C (p+d) - c - J d - (1 / 2 : ℝ) • H d d‖ := by
  simp only [Pi.neg_apply, neg_apply]
  rw [show -C (p+d) - (-c) - (-J d) - (1 / 2 : ℝ) • (-H d d) =
    -(C (p+d) - c - J d - (1 / 2 : ℝ) • H d d) by module]
  exact norm_neg _

theorem norm_neg_coeff_sub (C : (Space dim) → (Cubic dim)) (p q : (Space dim)) :
    ‖(-C) p - (-C) q‖ = ‖C p - C q‖ := by
  simp only [Pi.neg_apply, neg_sub_neg, norm_sub_rev]

theorem isGeodesicSegment_neg (C : (Space dim) → (Cubic dim)) (γ v : ℝ → (Space dim)) :
    IsGeodesicSegment C (-1) γ v ↔ IsGeodesicSegment (-C) 1 γ v := by
  have hk (c : (Cubic dim)) (u : (Space dim)) : K (-c) u u = -K c u u := by
    exact K_neg_coeff c u u
  simp only [IsGeodesicSegment, Pi.neg_apply, hk, neg_neg, one_smul,
    neg_smul, neg_one_smul]

theorem isShortGeodesic_neg (C : (Space dim) → (Cubic dim)) (p : (Space dim)) (r : ℝ) (P Q : (Space dim)) (γ v : ℝ → (Space dim)) :
    IsShortGeodesic C (-1) p r P Q γ v ↔ IsShortGeodesic (-C) 1 p r P Q γ v := by
  simp only [IsShortGeodesic, isGeodesicSegment_neg]

end EuclideanMidpointRigidity
end

section

noncomputable section
namespace EuclideanMidpointRigidity

variable {dim : ℕ}
open Set Metric

theorem obstruction_of_short_complementary_pairs {Ω : Set (Space dim)} {C : (Space dim) → (Cubic dim)} {p : (Space dim)}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffOn ℝ 2 C Ω)
    (hpairs : ArbitrarilyShortComplementaryPairs C p) (h : (Space dim)) :
    obstruction (C p) (fderiv ℝ C p) h = 0 := by
  let c := C p
  let J := fderiv ℝ C p
  let H : (SpatialHessian dim) := fderiv ℝ (fderiv ℝ C) p
  let e := obstruction c J h
  change e = 0
  by_contra he
  have hne : 0 < ‖e‖ := norm_pos_iff.mpr he
  let κ := ‖e‖ / 1000
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨r,hr,M,hM,L,hL,_hsub,hbound,hLip,hsmall⟩ := local_coefficient_bounds hΩ hp hC
  have hTaylor : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖C (p+d)-c-J d-(1/2 : ℝ)•H d d‖ ≤ η*‖d‖^2 := by
    intro η hη
    obtain ⟨ρ,hρ,_hsub,herr⟩ := exists_second_order_spatial_remainder hΩ hp hC hη
    exact ⟨ρ,hρ,herr⟩
  have hTaylorMinus : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ d : (Space dim), ‖d‖ < ρ →
      ‖(-C) (p+d)-(-c)-(-J) d-(1/2 : ℝ)•(-H) d d‖ ≤ η*‖d‖^2 := by
    intro η hη
    obtain ⟨ρ,hρ,herr⟩ := hTaylor η hη
    refine ⟨ρ,hρ,?_⟩
    intro d hd
    rw [neg_coeff_taylor_remainder]
    exact herr d hd
  obtain ⟨δPlus,hδPlus,hPlus⟩ := exists_short_geodesic_approximation
    C p c J H h r M L hr hM hL hbound hLip hsmall hTaylor κ hκ
  obtain ⟨δMinus,hδMinus,hMinus⟩ := exists_short_geodesic_approximation
    (-C) p (-c) (-J) (-H) h r M L hr hM hL
    (fun x hx ↦ by simpa only [Pi.neg_apply, norm_neg] using hbound x hx)
    (fun x hx y hy ↦ by simpa only [norm_neg_coeff_sub] using hLip x hx y hy)
    hsmall hTaylorMinus κ hκ
  obtain ⟨δPair,hδPair,hPair⟩ := hpairs r hr
  obtain ⟨ε,hε,hεδ⟩ := exists_between
    (show 0 < min δPlus (min δMinus (δPair/(‖h‖+1))) by positivity)
  have hεPlus : ε < δPlus := lt_of_lt_of_le hεδ (min_le_left _ _)
  have hεMinus : ε < δMinus := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans (min_le_left _ _))
  have hεEnd : ε < δPair/(‖h‖+1) := lt_of_lt_of_le hεδ
    ((min_le_right _ _).trans (min_le_right _ _))
  have hscalar : (ε/2)*‖h‖ < δPair := by
    have hh := (lt_div_iff₀ (show 0 < ‖h‖+1 by positivity)).mp hεEnd
    nlinarith [norm_nonneg h]
  have hP : p-(ε/2)•h ∈ ball p δPair := by
    rw [mem_ball, dist_eq_norm]
    have hh : p-(ε/2)•h-p = -((ε/2)•h) := by module
    rw [hh, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hscalar
  have hQ : p+(ε/2)•h ∈ ball p δPair := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hscalar
  obtain ⟨γPlus,vPlus,γMinus,vMinus,hγPlus,hγMinus,hcomp⟩ := hPair _ _ hP hQ
  have herrPlus := hPlus ε hε.le hεPlus γPlus vPlus hγPlus
  have herrMinus := hMinus ε hε.le hεMinus γMinus vMinus
    ((isShortGeodesic_neg C p r _ _ γMinus vMinus).mp hγMinus)
  let dPlus := approxDisplacement c J H h ε (1/2)
  let dMinus := approxDisplacement (-c) (-J) (-H) h ε (1/2)
  have hdefect : ‖dPlus+dMinus‖ ≤ 2*κ*ε^4 := by
    calc
      ‖dPlus+dMinus‖ = ‖(p+dPlus-γPlus (1/2))+(p+dMinus-γMinus (1/2))‖ := by
        congr 1
        have hsum : p+p = γPlus (1/2)+γMinus (1/2) := by
          calc
            p+p = (p-(ε/2)•h)+(p+(ε/2)•h) := by module
            _ = _ := hcomp.symm
        calc
          dPlus+dMinus = (p+dPlus)+(p+dMinus)-(p+p) := by module
          _ = _ := by rw [hsum]; module
      _ ≤ ‖p+dPlus-γPlus (1/2)‖+‖p+dMinus-γMinus (1/2)‖ := norm_add_le _ _
      _ ≤ κ*ε^4+κ*ε^4 := add_le_add
        (by simpa only [norm_sub_rev] using herrPlus)
        (by simpa only [norm_sub_rev] using herrMinus)
      _ = _ := by ring
  have hpoly : dPlus+dMinus = (ε^4/192)•e :=
    approxDisplacement_add_opposite_midpoint c J H h ε
  rw [hpoly, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hdefect
  have hε4 : 0 < ε^4 := pow_pos hε 4
  have hnorm : ‖e‖/192 ≤ 2*κ := by
    apply le_of_mul_le_mul_right (a := ε^4) _ hε4
    nlinarith
  dsimp [κ] at hnorm
  linarith

end EuclideanMidpointRigidity
end
end

section

namespace EuclideanMidpointRigidity
open Set

variable {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}

def QuarticOn (Ω : Set (Space d)) (C : Space d → Cubic d) : Prop :=
  ∀ ⦃p⦄, p ∈ Ω → ∀ h, obstruction (C p) (fderiv ℝ C p) h = 0

theorem obstruction_of_localMidpointInvariance (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ 2 C Ω)
    (hm : LocalMidpointInvariance Ω C) {p : Space d} (hp : p ∈ Ω) (h : Space d) :
    obstruction (C p) (fderiv ℝ C p) h = 0 :=
  obstruction_of_short_complementary_pairs hΩ hp hc
    (localMidpointInvariance_arbitrarilyShort hΩ hp hc hm) h

theorem QuarticOn.of_midpoint (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ 2 C Ω)
    (hm : LocalMidpointInvariance Ω C) : QuarticOn Ω C :=
  fun _ hp h ↦ obstruction_of_localMidpointInvariance hΩ hc hm hp h

end EuclideanMidpointRigidity
end


noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric)

namespace MidpointCatalogBridge.QuarticDetection
variable {d : ℕ}

abbrev FirstJet (d : ℕ) := Space d →L[ℝ] ConnectionTensor d

/-- Linear first-jet obstruction from the quartic midpoint expansion. -/
def quartic (c : ConnectionTensor d) (J : FirstJet d) (h : Space d) : Space d :=
  2 • c h ((J h) h h) + 5 • (J (c h h)) h h - 4 • (J h) h (c h h)

/-- Every symmetric first jet in the quartic kernel vanishes. -/
def Detects (c : ConnectionTensor d) : Prop :=
  ∀ J : FirstJet d, (∀ l : Space d, CubicSymmetric (J l)) →
    (∀ h : Space d, quartic c J h = 0) → J = 0

private theorem quartic_continuous (h : Space d) :
    Continuous (fun z : ConnectionTensor d × FirstJet d ↦ quartic z.1 z.2 h) := by
  unfold quartic
  fun_prop

private theorem quartic_smul (c : ConnectionTensor d) (r : ℝ) (J : FirstJet d) (h : Space d) :
    quartic c (r • J) h = r • quartic c J h := by
  simp only [quartic, ContinuousLinearMap.smul_apply, map_smul]
  module

private theorem symmetric_smul (r : ℝ) {c : ConnectionTensor d} (sym : CubicSymmetric c) :
    CubicSymmetric (r • c) := by
  intro u v w
  obtain ⟨one,two⟩ := sym u v w
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
  exact ⟨congrArg (fun x : ℝ ↦ r*x) one, congrArg (fun x : ℝ ↦ r*x) two⟩

private theorem closed_symmetric_jets :
    IsClosed {J : FirstJet d | ∀ l : Space d, CubicSymmetric (J l)} := by
  simp only [CubicSymmetric, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun l ↦ isClosed_iInter fun u ↦
    isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ ?_
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

/-- Detecting all symmetric first jets is open in the finite-dimensional coefficient tensor. -/
theorem isOpen_detects (d : ℕ) : IsOpen {c : ConnectionTensor d | Detects c} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro c hc
  let S := sphere (0 : FirstJet d) 1 ∩ {J | ∀ l : Space d, CubicSymmetric (J l)}
  have compact : IsCompact S := (isCompact_sphere _ _).inter_right closed_symmetric_jets
  have uniform : ∀ᶠ a in 𝓝 c, ∀ J ∈ S, ∃ h : Space d, quartic a J h ≠ 0 := by
    apply compact.eventually_forall_of_forall_eventually
    intro J hJ
    have nonzero : J ≠ 0 := by
      have hn : ‖J‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hJ.1
      intro zero
      rw [zero,norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨h, witness⟩ : ∃ h : Space d, quartic c J h ≠ 0 := by
      by_contra! all
      exact nonzero (hc J hJ.2 all)
    have nearby := (quartic_continuous h).continuousAt.eventually_ne
      (show (fun z : ConnectionTensor d × FirstJet d ↦ quartic z.1 z.2 h) (c,J) ≠ 0 from witness)
    exact nearby.mono fun z hz ↦ ⟨h,hz⟩
  filter_upwards [uniform] with a ha
  intro J sym vanish
  by_contra nonzero
  have positive := norm_pos_iff.mpr nonzero
  let N := ‖J‖⁻¹ • J
  have unit : ‖N‖ = 1 := by
    rw [show N = ‖J‖⁻¹ • J from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr positive), inv_mul_cancel₀ positive.ne']
  have symmetric (v : Space d) : CubicSymmetric (N v) := symmetric_smul _ (sym v)
  have member : N ∈ S := ⟨by simpa only [mem_sphere,dist_zero_right] using unit, symmetric⟩
  obtain ⟨h, witness⟩ := ha N member
  exact witness (by rw [show N = ‖J‖⁻¹ • J from rfl, quartic_smul, vanish, smul_zero])

/-- If a smooth field has zero derivative over an open set of values, each fiber it
meets there is open and closed relative to its preconnected domain. -/
theorem constant_of_open_detection {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Set E} {F : E → V} {L : Set V}
    (hΩ : IsOpen Ω) (conn : IsPreconnected Ω) (smooth : DifferentiableOn ℝ F Ω)
    (openL : IsOpen L) (zero : ∀ x ∈ Ω, F x ∈ L → fderiv ℝ F x = 0)
    {p : E} (hp : p ∈ Ω) (hit : F p ∈ L) : ∀ q ∈ Ω, F q = F p := by
  let U := Ω ∩ F ⁻¹' L
  have openU : IsOpen U := smooth.continuousOn.isOpen_inter_preimage hΩ openL
  have derivative : U.EqOn (fderiv ℝ F) 0 := by
    intro x hx
    exact zero x hx.1 hx.2
  have fiber : IsOpen (Ω ∩ F ⁻¹' {F p}) := by
    have known := openU.isOpen_inter_preimage_of_fderiv_eq_zero
      (smooth.mono inter_subset_left) derivative {F p}
    convert known using 1
    ext x
    change (x ∈ Ω ∧ F x = F p) ↔ ((x ∈ Ω ∧ F x ∈ L) ∧ F x = F p)
    exact ⟨fun hx ↦ ⟨⟨hx.1,hx.2.symm ▸ hit⟩,hx.2⟩,fun hx ↦ ⟨hx.1.1,hx.2⟩⟩
  let outside := Ω ∩ F ⁻¹' ({F p}ᶜ)
  have openV : IsOpen outside := smooth.continuousOn.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have disjoint : Disjoint (Ω ∩ F ⁻¹' {F p}) outside := Set.disjoint_left.mpr fun _ hu hv ↦ hv.2 hu.2
  have cover : Ω ⊆ (Ω ∩ F ⁻¹' {F p}) ∪ outside := by
    intro x hx
    by_cases eq : F x = F p
    · exact Or.inl ⟨hx,eq⟩
    · exact Or.inr ⟨hx,eq⟩
  have subset := conn.subset_left_of_subset_union fiber openV disjoint cover ⟨p,hp,hp,rfl⟩
  exact fun q hq ↦ (subset hq).2

private def entry (u v w : Space d) : ConnectionTensor d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ ⟪c u v, w⟫_ℝ
      map_add' := by intro c b; simp
      map_smul' := by intro r c; simp [real_inner_smul_left] }

private theorem derivative_symmetric {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    {p : Space d} (near : Ω ∈ 𝓝 p) (smooth : ContDiffOn ℝ ∞ B Ω)
    (sym : ∀ x ∈ Ω, CubicSymmetric (B x)) (v : Space d) : CubicSymmetric (fderiv ℝ B p v) := by
  have hd := ((smooth.contDiffAt near).differentiableAt (by simp)).hasFDerivAt
  have comparison (L R : ConnectionTensor d →L[ℝ] ℝ)
      (eq : ∀ x ∈ Ω, L (B x) = R (B x)) : L (fderiv ℝ B p v) = R (fderiv ℝ B p v) := by
    have germ : R ∘ B =ᶠ[𝓝 p] L ∘ B :=
      (show ∀ᶠ x in 𝓝 p, x ∈ Ω from near).mono fun x hx ↦ (eq x hx).symm
    have dl := (L.hasFDerivAt.comp p hd).congr_of_eventuallyEq germ
    exact DFunLike.congr_fun (dl.unique (R.hasFDerivAt.comp p hd)) v
  intro u w z
  exact ⟨comparison (entry u w z) (entry w u z) (fun x hx ↦ (sym x hx u w z).1),
    comparison (entry u w z) (entry u z w) (fun x hx ↦ (sym x hx u w z).2)⟩

/-- A single tensor with injective quartic first-jet obstruction forces the entire
smooth, symmetric, quartic-constrained field to be constant. -/
theorem constant_of_detecting_value {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    (hΩ : IsOpen Ω) (conn : IsPreconnected Ω) (smooth : ContDiffOn ℝ ∞ B Ω)
    (sym : ∀ x ∈ Ω, CubicSymmetric (B x))
    (equation : ∀ x ∈ Ω, ∀ h : Space d, quartic (B x) (fderiv ℝ B x) h = 0)
    {p : Space d} (hp : p ∈ Ω) (hit : Detects (B p)) : ∀ q ∈ Ω, B q = B p :=
  constant_of_open_detection hΩ conn (smooth.differentiableOn (by simp)) (isOpen_detects d)
    (fun x hx active ↦ active (fderiv ℝ B x)
      (derivative_symmetric (hΩ.mem_nhds hx) smooth sym) (equation x hx)) hp hit

end MidpointCatalogBridge.QuarticDetection
end

noncomputable section
open Set Filter
open scoped ContDiff Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
open EuclideanMidpointRigidity (Cubic)
namespace MidpointCatalogBridge.QuarticDetection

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

theorem cubic_readout {n d : ℕ} {Ω : Set (Space n)} {C : Space n → Cubic d}
    (smooth : ContDiffOn ℝ ∞ C Ω) :
    ContDiffOn ℝ ∞ (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) Ω ∧
    ∀ y, Ω ∈ 𝓝 y → ∀ v : Space n,
      ((fderiv ℝ C y v : Cubic d) : ConnectionTensor d) =
        fderiv ℝ (fun q ↦ ((C q : Cubic d) : ConnectionTensor d)) y v :=
  @linear_readout_calculus (Space n) (Cubic d) (ConnectionTensor d) _ _
    (EuclideanMidpointRigidity.cubicNormedAddCommGroup d)
    (EuclideanMidpointRigidity.cubicNormedSpace d) _ _
    (fun c ↦ c.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl) Ω C smooth


/-- The registered closed-endpoint midpoint condition supplies the raw quartic first-jet equation. -/
theorem quartic_of_registered_midpoint {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} (hΩ : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ B Ω)
    (sym : ∀ x ∈ Ω, CubicSymmetric (B x)) (midpoint : MidpointInvariant Ω B) :
    ∀ x ∈ Ω, ∀ h : Space d, quartic (B x) (fderiv ℝ B x) h = 0 := by
  obtain ⟨C,smoothC,agree⟩ := MidpointCatalogBridge.smooth_lift
    (EuclideanMidpointRigidity.cubicSubspace d) smooth
    (fun x hx ↦ MidpointCatalogBridge.symmetric_tensor (sym x hx))
  have canonical := MidpointCatalogBridge.canonical_of_registered hΩ smooth.continuousOn smoothC agree midpoint
  have smoothTwo : ContDiffOn ℝ 2 C Ω := smoothC.of_le (by
    first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | simp)
  have native := EuclideanMidpointRigidity.QuarticOn.of_midpoint hΩ smoothTwo canonical
  intro x hx h
  have atPoint : B =ᶠ[𝓝 x] fun y ↦ (C y : Cubic d).val :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Ω from hΩ.mem_nhds hx).mono fun y hy ↦ (agree y hy).symm
  have coeff (v : Space d) : fderiv ℝ B x v = (fderiv ℝ C x v : Cubic d).val :=
    (DFunLike.congr_fun (atPoint.fderiv_eq (𝕜 := ℝ)) v).trans
      ((cubic_readout smoothC).2 x (hΩ.mem_nhds hx) v).symm
  simp only [quartic, coeff, ← agree x hx]
  exact native hx h

/-- On a preconnected domain, a midpoint tensor that reaches the quartic
detection locus at one point is constant throughout the domain. -/
theorem registered_midpoint_constant_of_detecting_value {d : ℕ} {Ω : Set (Space d)}
    {B : Space d → ConnectionTensor d} (hΩ : IsOpen Ω) (conn : IsPreconnected Ω)
    (smooth : ContDiffOn ℝ ∞ B Ω) (sym : ∀ x ∈ Ω, CubicSymmetric (B x))
    (midpoint : MidpointInvariant Ω B) {p : Space d} (hp : p ∈ Ω) (hit : Detects (B p)) :
    ∀ q ∈ Ω, B q = B p :=
  constant_of_detecting_value hΩ conn smooth sym
    (quartic_of_registered_midpoint hΩ smooth sym midpoint) hp hit

end MidpointCatalogBridge.QuarticDetection
end

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace MidpointCatalogBridge.QuarticDetection

/-- A bounded lower semicontinuous natural-number rank is constant on a nonempty
open subset of every nonempty open patch. -/
theorem exists_open_constant_rank {E : Type*} [TopologicalSpace E]
    {Ω U : Set E} {rank : E → ℕ}
    (thresholds : ∀ k : ℕ, IsOpen (Ω ∩ {x | k ≤ rank x}))
    (openU : IsOpen U) (nonempty : U.Nonempty) (inside : U ⊆ Ω)
    (n : ℕ) (bound : ∀ x ∈ U, rank x ≤ n) :
    ∃ V : Set E, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∃ k : ℕ, ∀ x ∈ V, rank x = k := by
  induction n with
  | zero =>
    exact ⟨U,openU,nonempty,Subset.rfl,0,fun x hx ↦ Nat.le_zero.mp (bound x hx)⟩
  | succ n ih =>
    by_cases reached : ∃ x ∈ U, rank x = n+1
    · obtain ⟨p,hp,eq⟩ := reached
      let V := U ∩ (Ω ∩ {x | n+1 ≤ rank x})
      refine ⟨V,openU.inter (thresholds _),⟨p,hp,inside hp,by simp [eq]⟩,
        inter_subset_left,n+1,?_⟩
      exact fun x hx ↦ le_antisymm (bound x hx.1) hx.2.2
    · apply ih
      intro x hx
      have ne : rank x ≠ n+1 := fun eq ↦ reached ⟨x,hx,eq⟩
      have le := bound x hx
      omega

/-- On an open preconnected domain, it suffices to establish derivative vanishing
on the locally constant rank strata of any bounded lower semicontinuous rank. -/
theorem constant_of_vanishing_on_rank_strata {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set E} {F : E → W} {rank : E → ℕ} (hΩ : IsOpen Ω) (conn : IsPreconnected Ω)
    (smooth : ContDiffOn ℝ 1 F Ω)
    (thresholds : ∀ k : ℕ, IsOpen (Ω ∩ {x | k ≤ rank x}))
    (n : ℕ) (bound : ∀ x ∈ Ω, rank x ≤ n)
    (stationary : ∀ x ∈ Ω, (∀ᶠ y in 𝓝 x, rank y = rank x) → fderiv ℝ F x = 0) :
    ∃ c : W, ∀ x ∈ Ω, F x = c := by
  have denseZero (x : E) (hx : x ∈ Ω) (r : ℝ) (hr : 0 < r) :
      ∃ y ∈ Ω, y ∈ ball x r ∧ fderiv ℝ F y = 0 := by
    let U := Ω ∩ ball x r
    have sub : U ⊆ Ω := inter_subset_left
    have hn : U.Nonempty := ⟨x,hx,mem_ball_self hr⟩
    obtain ⟨V,openV,⟨y,hy⟩,subV,k,constant⟩ :=
      exists_open_constant_rank thresholds (hΩ.inter isOpen_ball) hn sub n
        (fun q hq ↦ bound q (sub hq))
    refine ⟨y,(subV hy).1,(subV hy).2,stationary y (subV hy).1 ?_⟩
    exact (show ∀ᶠ q in 𝓝 y, q ∈ V from openV.mem_nhds hy).mono
      fun q hq ↦ (constant q hq).trans (constant y hy).symm
  apply hΩ.exists_is_const_of_fderiv_eq_zero conn (smooth.differentiableOn (by norm_num))
  intro x hx
  change fderiv ℝ F x = 0
  by_contra nonzero
  have hc := smooth.continuousOn_fderiv_of_isOpen hΩ (le_refl 1) x hx
  obtain ⟨r,hr,close⟩ := Metric.continuousWithinAt_iff.mp hc _ (norm_pos_iff.mpr nonzero)
  obtain ⟨y,hy,near,zero⟩ := denseZero x hx r hr
  have contradiction := close hy (mem_ball.mp near)
  simp [zero] at contradiction

end MidpointCatalogBridge.QuarticDetection
end

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace MidpointCatalogBridge.QuarticDetection

private theorem finite_sum_hasDerivAt {I : Type*} {t : ℝ} (f : I → ℝ → ℝ) (v : I → ℝ)
    (hf : ∀ i, HasDerivAt (f i) (v i) t) (S : Finset I) :
    HasDerivAt (fun s ↦ ∑ i ∈ S, f i s) (∑ i ∈ S, v i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert i S outside ih =>
    simpa only [Finset.sum_insert outside, Pi.add_apply] using (hf i).add ih

/-- Twice differentiating the constant square norm of a finite family along one
coordinate line gives the corresponding energy identity. Only the line germ is needed. -/
theorem second_square_norm_identity {I : Type*} [Fintype I] (f g : I → ℝ → ℝ) (a : I → ℝ)
    (first : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, HasDerivAt (f i) (g i t) t)
    (second : ∀ i, HasDerivAt (g i) (a i) 0)
    (constant : (fun t : ℝ ↦ ∑ i, f i t * f i t) =ᶠ[𝓝 0]
      fun _ ↦ ∑ i, f i 0 * f i 0) :
    ∑ i, ((g i 0)^2 + f i 0 * a i) = 0 := by
  classical
  have perpendicular : (fun t : ℝ ↦ ∑ i, f i t * g i t) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [first, eventually_eventually_nhds.mpr constant] with t ht localNorm
    have product (i : I) : HasDerivAt (fun s ↦ f i s * f i s) (2*(f i t*g i t)) t := by
      convert (ht i).mul (ht i) using 1 <;> ring
    have derivative := finite_sum_hasDerivAt _ _ product Finset.univ
    have zero := derivative.unique ((hasDerivAt_const t _).congr_of_eventuallyEq localNorm)
    rw [← Finset.mul_sum] at zero
    exact (mul_eq_zero.mp zero).resolve_left (by norm_num)
  have product (i : I) : HasDerivAt (fun s ↦ f i s * g i s) ((g i 0)^2 + f i 0*a i) 0 := by
    convert (first.self_of_nhds i).mul (second i) using 1 <;> ring
  exact (finite_sum_hasDerivAt _ _ product Finset.univ).unique
    ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq perpendicular)

/-- For a finite array of harmonic scalar components with constant square norm,
every first coordinate derivative is zero. The hypotheses are real coordinate
line germs at one point, so the result applies on arbitrary open domains. -/
theorem zero_gradient_of_harmonic_constant_norm {I D : Type*} [Fintype I] [Fintype D]
    (value : I → ℝ) (f g : D → I → ℝ → ℝ) (acceleration : D → I → ℝ)
    (base : ∀ k i, f k i 0 = value i)
    (first : ∀ k, ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, HasDerivAt (f k i) (g k i t) t)
    (second : ∀ k i, HasDerivAt (g k i) (acceleration k i) 0)
    (constant : ∀ k, (fun t : ℝ ↦ ∑ i, f k i t * f k i t) =ᶠ[𝓝 0]
      fun _ ↦ ∑ i, f k i 0 * f k i 0)
    (harmonic : ∀ i, ∑ k, acceleration k i = 0) : ∀ k i, g k i 0 = 0 := by
  classical
  have along (k : D) : ∑ i, ((g k i 0)^2 + value i * acceleration k i) = 0 := by
    simpa only [base] using second_square_norm_identity (f k) (g k) (acceleration k)
      (first k) (second k) (constant k)
  have traceTerm : (∑ k, ∑ i, value i * acceleration k i) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,harmonic,mul_zero,Finset.sum_const_zero]
  have total : (∑ k, ∑ i, (g k i 0)^2) = 0 := calc
    _ = (∑ k, ∑ i, (g k i 0)^2) + ∑ k, ∑ i, value i * acceleration k i := by
      rw [traceTerm,add_zero]
    _ = ∑ k, ∑ i, ((g k i 0)^2 + value i * acceleration k i) := by
      simp only [Finset.sum_add_distrib]
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ along k
  intro k i
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ Finset.sum_nonneg (fun l _ ↦ sq_nonneg (g j l 0)))).mp total k (Finset.mem_univ k)
  have entry := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ ↦ sq_nonneg (g k l 0))).mp row i (Finset.mem_univ i)
  exact eq_zero_of_pow_eq_zero entry

end MidpointCatalogBridge.QuarticDetection
end

section
open scoped BigOperators
namespace MidpointCatalogBridge.QuarticDetection

/-- In Euclidean coordinates the differentiated Killing equation and constant trace
force every coefficient of a symmetric two-tensor to be harmonic. The first two
indices of H are derivative slots, and the last two are its tensor slots. -/
theorem harmonic_of_killing_constant_trace {D : Type*} [Fintype D]
    (H : D → D → D → D → ℝ)
    (derivSym : ∀ a b i j, H a b i j = H b a i j)
    (tensorSym : ∀ a b i j, H a b i j = H a b j i)
    (killing : ∀ r a i j, H r a i j + H r i j a + H r j a i = 0)
    (trace : ∀ a b, ∑ k, H a b k k = 0) :
    ∀ i j, ∑ k, H k k i j = 0 := by
  classical
  have div (r j : D) : (∑ k, H r k k j) = 0 := by
    have row (k : D) : H r k k j + H r k k j + H r j k k = 0 := by
      have eq := killing r k k j
      rwa [tensorSym r k j k] at eq
    have total : (∑ k, (H r k k j + H r k k j + H r j k k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ row k
    simp only [Finset.sum_add_distrib,trace,add_zero] at total
    linarith
  intro i j
  have row (k : D) : H k k i j + H i k k j + H j k k i = 0 := by
    have eq := killing k k i j
    rwa [derivSym k i j k,tensorSym i k j k,derivSym k j k i] at eq
  have total : (∑ k, (H k k i j + H i k k j + H j k k i)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ row k
  simpa only [Finset.sum_add_distrib,div,add_zero] using total

end MidpointCatalogBridge.QuarticDetection
end

noncomputable section
open Set Filter
open scoped BigOperators ContDiff Topology
namespace MidpointCatalogBridge.QuarticDetection

/-- A smooth finite array on an open set has zero first derivative in each of the
given directions when its coordinate Laplacians vanish and its squared norm is constant. -/
theorem harmonic_components_have_zero_derivative {E I D : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] [Fintype D] {Ω : Set E} {p : E}
    (openΩ : IsOpen Ω) (hp : p ∈ Ω) (F : I → E → ℝ) (v : D → E)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (F i) Ω)
    (constant : ∀ q ∈ Ω, (∑ i, F i q * F i q) = ∑ i, F i p * F i p)
    (harmonic : ∀ i, (∑ k, fderiv ℝ (fun x ↦ fderiv ℝ (F i) x (v k)) p (v k)) = 0) :
    ∀ k i, fderiv ℝ (F i) p (v k) = 0 := by
  let X (k : D) (t : ℝ) := p+t • v k
  let f (k : D) (i : I) (t : ℝ) := F i (X k t)
  let g (k : D) (i : I) (t : ℝ) := fderiv ℝ (F i) (X k t) (v k)
  let a (k : D) (i : I) := fderiv ℝ (fun x ↦ fderiv ℝ (F i) x (v k)) p (v k)
  have base (k : D) : X k 0=p := by simp [X]
  have dX (k : D) (t : ℝ) : HasDerivAt (X k) (v k) t := by
    simpa only [X,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (v k)).const_add p
  have near (k : D) : ∀ᶠ t in 𝓝 (0:ℝ), X k t ∈ Ω :=
    (dX k 0).continuousAt (openΩ.mem_nhds ((base k).symm ▸ hp))
  have first (k : D) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, HasDerivAt (f k i) (g k i t) t := by
    filter_upwards [near k] with t ht
    intro i
    exact (((smooth i).contDiffAt (openΩ.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dX k t)
  have second (k : D) (i : I) : HasDerivAt (g k i) (a k i) 0 := by
    have hs := ((smooth i).contDiffAt (openΩ.mem_nhds hp)).fderiv_right (m := ∞) (by simp)
    have hh : ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ (F i) x (v k)) p := hs.clm_apply contDiffAt_const
    exact (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (dX k 0) (base k).symm
  have localNorm (k : D) : (fun t : ℝ ↦ ∑ i, f k i t * f k i t) =ᶠ[𝓝 0]
      fun _ ↦ ∑ i, f k i 0 * f k i 0 := by
    filter_upwards [near k] with t ht
    simpa only [f,base k] using constant (X k t) ht
  have result := zero_gradient_of_harmonic_constant_norm (fun i ↦ F i p) f g a
    (fun k i ↦ congrArg (F i) (base k)) first second localNorm harmonic
  simpa only [g,base] using result

end MidpointCatalogBridge.QuarticDetection
end
