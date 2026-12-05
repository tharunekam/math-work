import OMAStatements.S_arxiv_2609_07551
import Mathlib

/- The LinearField lemmas in this research file are staged for kernel replay. -/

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

def obstruction (c : (Cubic d)) (J : (Space d) →L[ℝ] (Cubic d)) (h : (Space d)) : (Space d) :=
  2 • K c h (K (J h) h h) + 5 • K (J (K c h h)) h h - 4 • K (J h) h (K c h h)

theorem K_symm (c : (Cubic d)) (u v : (Space d)) : K c u v = K c v u := c.property.1 u v

theorem K_selfAdjoint (c : (Cubic d)) (u v w : (Space d)) :
    ⟪K c u v, w⟫_ℝ = ⟪v, K c u w⟫_ℝ := c.property.2 u v w

@[simp] theorem K_add_coeff (c a : (Cubic d)) (u v : (Space d)) :
    K (c + a) u v = K c u v + K a u v := rfl

@[simp] theorem K_add_left (c : (Cubic d)) (u v w : (Space d)) :
    K c (u + v) w = K c u w + K c v w := by simp [K]

@[simp] theorem K_add_right (c : (Cubic d)) (u v w : (Space d)) :
    K c u (v + w) = K c u v + K c u w := by simp [K]

end EuclideanMidpointRigidity
end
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


noncomputable section
open scoped InnerProductSpace

namespace EuclideanMidpointRigidity.LinearField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the contracted quartic and its value in the flow direction
force both remaining scalar contractions to vanish. -/
theorem pairings_eq_zero (u t : ℝ)
    (differentiated : 30 * u = 9 * t)
    (contracted : 5 * u = 2 * t) : u = 0 ∧ t = 0 := by
  constructor <;> linarith only [differentiated, contracted]

/-- At a stationary unit direction for the quartic diagonal of a linear cubic
field, the contracted quartic identities force the diagonal value to vanish.

For the native field derivative J, the intended substitutions are
G = K (J v) v v, B w = K (J w) v v, A = B.adjoint v and BG = B G.
The stationary relation is the constrained-gradient equation. -/
theorem critical_quartic_value_eq_zero (v A G BG : E) (p : ℝ)
    (diagonal : ⟪v, G⟫_ℝ = p)
    (stationary : A + (3 : ℝ) • G = (4 * p) • v)
    (adjoint_pairing : ⟪v, BG⟫_ℝ = ⟪A, G⟫_ℝ)
    (radial : 5 * ⟪A, G⟫_ℝ = 2 * ‖G‖ ^ 2)
    (differentiated : 30 * ⟪A, BG⟫_ℝ = 9 * ⟪G, BG⟫_ℝ)
    (contracted : 5 * ⟪A, BG⟫_ℝ = 2 * ⟪G, BG⟫_ℝ) : p = 0 := by
  obtain ⟨zeroA, zeroG⟩ := pairings_eq_zero _ _ differentiated contracted
  have atBG := congrArg (fun z : E ↦ ⟪z, BG⟫_ℝ) stationary
  simp only [inner_add_left, real_inner_smul_left, zeroA, zeroG,
    mul_zero, zero_add, adjoint_pairing] at atBG
  have product : p * ‖G‖ ^ 2 = 0 := by
    have multiplied := congrArg (fun t : ℝ ↦ p * t) radial
    nlinarith only [multiplied, atBG]
  rcases mul_eq_zero.mp product with zeroP | zeroNorm
  · exact zeroP
  · have vectorZero : G = 0 := by
      apply norm_eq_zero.mp
      nlinarith only [zeroNorm, norm_nonneg G]
    simpa only [vectorZero, inner_zero_right] using diagonal.symm

/-- Once the quartic diagonal vanishes identically, its zero gradient and the
radial quartic contraction eliminate the two cubic vector fields. -/
theorem vectors_eq_zero_of_gradient_eq_zero (A G : E)
    (gradient : A + (3 : ℝ) • G = 0)
    (radial : 5 * ⟪A, G⟫_ℝ = 2 * ‖G‖ ^ 2) : A = 0 ∧ G = 0 := by
  have innerGradient := congrArg (fun z : E ↦ ⟪z, G⟫_ℝ) gradient
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    zero_inner] at innerGradient
  have vectorZero : G = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [innerGradient, radial, norm_nonneg G]
  exact ⟨by simpa only [vectorZero, smul_zero, add_zero] using gradient, vectorZero⟩

end EuclideanMidpointRigidity.LinearField

#print axioms EuclideanMidpointRigidity.LinearField.critical_quartic_value_eq_zero
#print axioms EuclideanMidpointRigidity.LinearField.vectors_eq_zero_of_gradient_eq_zero
end


noncomputable section
open Set Filter
open scoped InnerProductSpace Topology
namespace EuclideanMidpointRigidity.LinearField

variable {d : ℕ}

private theorem zero_cubic_product (v w : Space d) :
    K (0 : Cubic d) v w = 0 := rfl

private theorem mixed_inner (c : Cubic d) (v w : Space d) :
    ⟪K c v w, v⟫_ℝ = ⟪K c v v, w⟫_ℝ :=
  (K_selfAdjoint c v w v).trans (real_inner_comm _ _)

private theorem affine_direction_derivative (v w : Space d) :
    HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v

/-- A symmetric cubic is determined by its scalar diagonal. -/
theorem cubic_eq_zero_of_diagonal_zero (c : Cubic d)
    (diagonal : ∀ v : Space d, ⟪K c v v, v⟫_ℝ = 0) : c = 0 := by
  have squareZero (v : Space d) : K c v v = 0 := by
    apply ext_inner_right ℝ
    intro w
    let γ := fun t : ℝ ↦ v + t • w
    have atZero : γ 0 = v := by simp [γ]
    have dγ : HasDerivAt γ w 0 := affine_direction_derivative v w
    have derivative :=
      (hasDerivAt_K (hasDerivAt_const 0 c) dγ dγ).inner ℝ dγ
    have constantDerivative :
        HasDerivAt (fun t ↦ ⟪K c (γ t) (γ t), γ t⟫_ℝ) 0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ diagonal (γ t))
    have equation := derivative.unique constantDerivative
    simp only [atZero, zero_cubic_product, zero_add, K_symm c w v,
      inner_add_left, mixed_inner] at equation
    simp only [zero_inner]
    linarith
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change K c u v = 0
  have twice := squareZero (u + v)
  simp only [K_add_left, K_add_right, squareZero u, squareZero v,
    K_symm c v u, zero_add, add_zero] at twice
  have scaled : (2 : ℝ) • K c u v = 0 := by
    simpa only [two_smul] using twice
  exact (smul_eq_zero.mp scaled).resolve_left (by norm_num)

/-- The directional derivative of the quartic diagonal of a linear cubic field. -/
theorem quartic_diagonal_hasDerivAt (J : Space d →L[ℝ] Cubic d)
    (v w : Space d) :
    HasDerivAt
      (fun t : ℝ ↦
        ⟪K (J (v + t • w)) (v + t • w) (v + t • w), v + t • w⟫_ℝ)
      (⟪K (J w) v v, v⟫_ℝ + 3 * ⟪K (J v) v v, w⟫_ℝ) 0 := by
  let γ := fun t : ℝ ↦ v + t • w
  have atZero : γ 0 = v := by simp [γ]
  have dγ : HasDerivAt γ w 0 := affine_direction_derivative v w
  have derivative :=
    (hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 dγ) dγ dγ).inner ℝ dγ
  convert derivative using 1
  simp only [atZero, Function.comp_apply, K_symm (J v) w v,
    inner_add_left, mixed_inner]
  ring

/-- The vanishing quartic diagonal and the radial quartic obstruction determine
the entire linear cubic field. -/
theorem linear_field_eq_zero_of_quartic_diagonal_zero
    (J : Space d →L[ℝ] Cubic d)
    (diagonal : ∀ v : Space d, ⟪K (J v) v v, v⟫_ℝ = 0)
    (quartic : ∀ v : Space d, obstruction (J v) J v = 0) : J = 0 := by
  have differentiated (v w : Space d) :
      ⟪K (J w) v v, v⟫_ℝ + 3 * ⟪K (J v) v v, w⟫_ℝ = 0 := by
    have constantDerivative :
        HasDerivAt
          (fun t : ℝ ↦
            ⟪K (J (v + t • w)) (v + t • w) (v + t • w), v + t • w⟫_ℝ)
          0 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ diagonal (v + t • w))
    exact (quartic_diagonal_hasDerivAt J v w).unique constantDerivative
  have cubicVectorZero (v : Space d) : K (J v) v v = 0 := by
    have derivative := differentiated v (K (J v) v v)
    have radial := contract_obstruction (J v) J v
    rw [quartic v, zero_inner, real_inner_self_eq_norm_sq] at radial
    rw [real_inner_self_eq_norm_sq] at derivative
    apply norm_eq_zero.mp
    nlinarith only [derivative, radial, norm_nonneg (K (J v) v v)]
  apply ContinuousLinearMap.ext
  intro w
  change J w = 0
  apply cubic_eq_zero_of_diagonal_zero
  intro v
  simpa only [cubicVectorZero v, zero_inner, mul_zero, add_zero]
    using differentiated v w

end EuclideanMidpointRigidity.LinearField
end

#print axioms EuclideanMidpointRigidity.LinearField.cubic_eq_zero_of_diagonal_zero
#print axioms EuclideanMidpointRigidity.LinearField.linear_field_eq_zero_of_quartic_diagonal_zero
