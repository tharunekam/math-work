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
    inner_zero_left] at innerGradient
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
    simp only [inner_zero_left]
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
  all_goals
    first
    | rfl
    | (funext t; rfl)
    | (try simp [γ, Function.comp_apply, K_symm (J v) w v,
         inner_add_left, mixed_inner]) <;> ring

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
    rw [quartic v, inner_zero_left, real_inner_self_eq_norm_sq] at radial
    rw [real_inner_self_eq_norm_sq] at derivative
    apply norm_eq_zero.mp
    nlinarith only [derivative, radial, norm_nonneg (K (J v) v v)]
  apply ContinuousLinearMap.ext
  intro w
  change J w = 0
  apply cubic_eq_zero_of_diagonal_zero
  intro v
  simpa only [cubicVectorZero v, inner_zero_left, mul_zero, add_zero]
    using differentiated v w

end EuclideanMidpointRigidity.LinearField
end

#print axioms EuclideanMidpointRigidity.LinearField.cubic_eq_zero_of_diagonal_zero
#print axioms EuclideanMidpointRigidity.LinearField.linear_field_eq_zero_of_quartic_diagonal_zero

noncomputable section

open scoped InnerProductSpace

namespace EuclideanMidpointRigidity.OperatorRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric family of skew operators vanishes. -/
theorem symmetric_skew_family_eq_zero (D : E → E → E)
    (symmetric : ∀ x y, D x y = D y x)
    (skew : ∀ x y z, ⟪D x y, z⟫_ℝ + ⟪y, D x z⟫_ℝ = 0) :
    ∀ x y, D x y = 0 := by
  intro x y
  apply ext_inner_right ℝ
  intro z
  simp only [inner_zero_left]
  have first := skew x y z
  have second := skew y z x
  have third := skew z x y
  rw [symmetric x z] at first
  rw [symmetric y x] at second
  rw [symmetric z y] at third
  have flipFirst := real_inner_comm y (D z x)
  have flipSecond := real_inner_comm z (D x y)
  have flipThird := real_inner_comm x (D y z)
  linarith only [first, second, third, flipFirst, flipSecond, flipThird]

/-- A skew operator whose square is skew vanishes. -/
theorem skew_map_eq_zero_of_skew_square (D : E →L[ℝ] E)
    (skew : ∀ x y, ⟪D x, y⟫_ℝ + ⟪x, D y⟫_ℝ = 0)
    (square : ∀ x y, ⟪D (D x), y⟫_ℝ + ⟪x, D (D y)⟫_ℝ = 0) :
    D = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change D x = 0
  have squareDiagonal := square x x
  have squareSymmetry := real_inner_comm (D (D x)) x
  have normIdentity := skew x (D x)
  rw [real_inner_self_eq_norm_sq] at normIdentity
  apply norm_eq_zero.mp
  nlinarith only [squareDiagonal, squareSymmetry, normIdentity, norm_nonneg (D x)]

/-- The skew negative-square relation in the pure-trace prolongation forces its
first-derivative operator to vanish. -/
theorem skew_map_eq_zero_of_skew_negative_square (D Q : E →L[ℝ] E)
    (skewD : ∀ x y, ⟪D x, y⟫_ℝ + ⟪x, D y⟫_ℝ = 0)
    (skewQ : ∀ x y, ⟪Q x, y⟫_ℝ + ⟪x, Q y⟫_ℝ = 0)
    (negativeSquare : ∀ x, Q x = -D (D x)) : D = 0 := by
  apply skew_map_eq_zero_of_skew_square D skewD
  intro x y
  have equation := skewQ x y
  rw [negativeSquare x, negativeSquare y, inner_neg_left, inner_neg_right] at equation
  linarith only [equation]

end EuclideanMidpointRigidity.OperatorRigidity
end

#print axioms EuclideanMidpointRigidity.OperatorRigidity.symmetric_skew_family_eq_zero
#print axioms EuclideanMidpointRigidity.OperatorRigidity.skew_map_eq_zero_of_skew_negative_square

noncomputable section

open Set Filter
open scoped InnerProductSpace Topology

namespace EuclideanMidpointRigidity.LinearField

variable {d : ℕ}

private theorem cubic_smul_product (r : ℝ) (c : Cubic d) (u v : Space d) :
    K (r • c) u v = r • K c u v := rfl

/-- The two contracted pairings vanish for a linear cubic field satisfying the
quartic obstruction at every pair of base and test directions. -/
theorem universal_quartic_pairings_eq_zero
    (J : Space d →L[ℝ] Cubic d)
    (quartic : ∀ w v : Space d, obstruction (J w) J v = 0)
    (v : Space d) :
    let G := K (J v) v v
    let T := K (J G) v v
    ⟪K (J T) v v, v⟫_ℝ = 0 ∧ ⟪G, T⟫_ℝ = 0 := by
  let F : Space d → Space d := fun x ↦ K (J x) x x
  let G := F v
  let T := K (J G) v v
  change ⟪K (J T) v v, v⟫_ℝ = 0 ∧ ⟪G, T⟫_ℝ = 0
  let γ : ℝ → Space d := fun t ↦ v + t • G
  have atZero : γ 0 = v := by simp [γ]
  have dγ : HasDerivAt γ G 0 := affine_direction_derivative v G
  have balance :
      K (J G) v v + K (J v) G v + K (J v) v G = (6 : ℝ) • T := by
    have equation := quartic v v
    simp only [obstruction, ← Nat.cast_smul_eq_nsmul ℝ] at equation
    change (2 : ℝ) • K (J v) v G + (5 : ℝ) • T -
      (4 : ℝ) • K (J v) v G = 0 at equation
    rw [K_symm (J v) G v]
    change T + K (J v) v G + K (J v) v G = (6 : ℝ) • T
    linear_combination (norm := module) -equation
  have dG : HasDerivAt (F ∘ γ) ((6 : ℝ) • T) 0 := by
    have derivative :=
      hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 dγ) dγ dγ
    change HasDerivAt (fun t ↦ K (J (γ t)) (γ t) (γ t)) ((6 : ℝ) • T) 0
    simpa only [Function.comp_apply, atZero, balance] using derivative
  let H : ℝ → Space d := fun t ↦ K (J (F (γ t))) (γ t) (γ t)
  have dH : HasDerivAt H
      ((6 : ℝ) • K (J T) v v + K (J G) G v + K (J G) v G) 0 := by
    have derivative :=
      hasDerivAt_K (J.hasFDerivAt.comp_hasDerivAt 0 dG) dγ dγ
    simpa only [H, G, Function.comp_apply, atZero, map_smul, cubic_smul_product]
      using derivative
  have atGZero : (F ∘ γ) 0 = G := by
    change F (γ 0) = G
    rw [atZero]
  have atHZero : H 0 = T := by
    change K (J (F (γ 0))) (γ 0) (γ 0) = T
    rw [atZero]
  have zeroScalar (t : ℝ) :
      5 * ⟪H t, γ t⟫_ℝ - 2 * ⟪(F ∘ γ) t, (F ∘ γ) t⟫_ℝ = 0 := by
    have equation := contract_obstruction (J (γ t)) J (γ t)
    rw [quartic (γ t) (γ t), inner_zero_left] at equation
    exact equation.symm
  have scalarDerivative :=
    ((dH.inner ℝ dγ).const_mul 5).sub ((dG.inner ℝ dG).const_mul 2)
  have constantDerivative :
      HasDerivAt
        (fun t ↦ 5 * ⟪H t, γ t⟫_ℝ -
          2 * ⟪(F ∘ γ) t, (F ∘ γ) t⟫_ℝ) 0 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall zeroScalar)
  have differentiated := scalarDerivative.unique constantDerivative
  simp only [atZero, atHZero, atGZero, inner_add_left,
    real_inner_smul_left, real_inner_smul_right,
    K_symm (J G) G v, mixed_inner (J G) v G, real_inner_comm T G] at differentiated
  have first : 30 * ⟪K (J T) v v, v⟫_ℝ = 9 * ⟪G, T⟫_ℝ := by
    dsimp only [T] at differentiated ⊢
    have pairingSymmetry := real_inner_comm (K (J G) v v) G
    linarith only [differentiated, pairingSymmetry]
  have second : 5 * ⟪K (J T) v v, v⟫_ℝ = 2 * ⟪G, T⟫_ℝ := by
    have equation := contract_obstruction (J G) J v
    rw [quartic G v, inner_zero_left] at equation
    change 0 = 5 * ⟪K (J T) v v, v⟫_ℝ - 2 * ⟪T, G⟫_ℝ at equation
    have symmetry := real_inner_comm T G
    linarith only [equation, symmetry]
  exact pairings_eq_zero _ _ first second

end EuclideanMidpointRigidity.LinearField
end

#print axioms EuclideanMidpointRigidity.LinearField.universal_quartic_pairings_eq_zero

noncomputable section

open scoped InnerProductSpace

namespace EuclideanMidpointRigidity.LinearField

variable {d : ℕ}

/-- A weighted stationary equation for the quartic diagonal forces its value
to vanish under the universal linear-field obstruction. -/
theorem diagonal_eq_zero_of_weighted_stationarity
    (J : Space d →L[ℝ] Cubic d)
    (quartic : ∀ w v : Space d, obstruction (J w) J v = 0)
    (v : Space d) (a b : ℝ) (nonzero : b ≠ 0)
    (stationary : ∀ w : Space d,
      a * (⟪K (J w) v v, v⟫_ℝ + 3 * ⟪K (J v) v v, w⟫_ℝ) =
        b * ⟪K (J v) v v, v⟫_ℝ * ⟪v, w⟫_ℝ) :
    ⟪K (J v) v v, v⟫_ℝ = 0 := by
  let G := K (J v) v v
  let T := K (J G) v v
  let p := ⟪G, v⟫_ℝ
  change p = 0
  have pairings := universal_quartic_pairings_eq_zero J quartic v
  change ⟪K (J T) v v, v⟫_ℝ = 0 ∧ ⟪G, T⟫_ℝ = 0 at pairings
  have atT := stationary T
  change a * (⟪K (J T) v v, v⟫_ℝ + 3 * ⟪G, T⟫_ℝ) =
    b * p * ⟪v, T⟫_ℝ at atT
  simp only [pairings.1, pairings.2, mul_zero, zero_add] at atT
  have zeroProduct : p * ⟪v, T⟫_ℝ = 0 := by
    have multiplied : b * (p * ⟪v, T⟫_ℝ) = 0 := by
      simpa only [mul_assoc] using atT.symm
    exact (mul_eq_zero.mp multiplied).resolve_left nonzero
  have radial : 5 * ⟪v, T⟫_ℝ = 2 * ‖G‖ ^ 2 := by
    have equation := contract_obstruction (J v) J v
    rw [quartic v v, inner_zero_left, real_inner_self_eq_norm_sq] at equation
    change 0 = 5 * ⟪T, v⟫_ℝ - 2 * ‖G‖ ^ 2 at equation
    have symmetry := real_inner_comm T v
    linarith only [equation, symmetry]
  have product : p * ‖G‖ ^ 2 = 0 := by
    have multiplied := congrArg (fun t : ℝ ↦ p * t) radial
    nlinarith only [multiplied, zeroProduct]
  rcases mul_eq_zero.mp product with zeroP | zeroNorm
  · exact zeroP
  · have zeroG : G = 0 := by
      apply norm_eq_zero.mp
      nlinarith only [zeroNorm, norm_nonneg G]
    change ⟪G, v⟫_ℝ = 0
    simp only [zeroG, inner_zero_left]

/-- Every constrained stationary value of the quartic diagonal vanishes. -/
theorem critical_diagonal_eq_zero
    (J : Space d →L[ℝ] Cubic d)
    (quartic : ∀ w v : Space d, obstruction (J w) J v = 0)
    (v : Space d)
    (stationary : ∀ w : Space d,
      ⟪K (J w) v v, v⟫_ℝ + 3 * ⟪K (J v) v v, w⟫_ℝ =
        4 * ⟪K (J v) v v, v⟫_ℝ * ⟪v, w⟫_ℝ) :
    ⟪K (J v) v v, v⟫_ℝ = 0 :=
  diagonal_eq_zero_of_weighted_stationarity J quartic v 1 4 (by norm_num)
    (fun w ↦ by simpa only [one_mul] using stationary w)

end EuclideanMidpointRigidity.LinearField
end

#print axioms EuclideanMidpointRigidity.LinearField.diagonal_eq_zero_of_weighted_stationarity

noncomputable section

open Set Filter Metric
open scoped InnerProductSpace Topology

namespace EuclideanMidpointRigidity.LinearField

variable {d : ℕ}

/-- Every linear cubic field satisfying the quartic midpoint obstruction
at every base and test direction vanishes. -/
theorem linear_field_eq_zero
    (J : Space d →L[ℝ] Cubic d)
    (quartic : ∀ w v : Space d, obstruction (J w) J v = 0) : J = 0 := by
  refine linear_field_eq_zero_of_quartic_diagonal_zero J ?_ (fun v ↦ quartic v v)
  intro x
  by_contra nonzero
  let φ : Space d → ℝ := fun v ↦ ⟪K (J v) v v, v⟫_ℝ
  let R : ℝ := ‖x‖ + 1
  let Ψ : Space d → ℝ := fun v ↦ (R ^ 2 - ⟪v, v⟫_ℝ) * φ v
  have positiveR : 0 < R := by
    dsimp [R]
    linarith only [norm_nonneg x]
  have continuousφ : Continuous φ := by
    let inc : Cubic d →L[ℝ] (Space d →L[ℝ] Space d →L[ℝ] Space d) :=
      (cubicSubspace d).subtypeL
    have continuousJ : Continuous (fun v : Space d ↦ inc (J v)) :=
      inc.continuous.comp J.continuous
    exact ((continuousJ.clm_apply continuous_id).clm_apply continuous_id).inner continuous_id
  have continuousΨ : Continuous Ψ :=
    (continuous_const.sub (continuous_id.inner continuous_id)).mul continuousφ
  have insideX : x ∈ closedBall (0 : Space d) R := by
    simp only [mem_closedBall, dist_zero_right]
    dsimp [R]
    linarith
  have nonzeroAtX : Ψ x ≠ 0 := by
    apply mul_ne_zero _ nonzero
    apply ne_of_gt
    rw [real_inner_self_eq_norm_sq]
    dsimp [R]
    nlinarith only [norm_nonneg x]
  obtain ⟨v, closed, _, maximum⟩ :=
    (isCompact_closedBall (0 : Space d) R).exists_sSup_image_eq_and_ge
      ⟨0, mem_closedBall_self positiveR.le⟩ (continuousΨ.pow 2).continuousOn
  have positiveMaximum : 0 < Ψ v ^ 2 :=
    (sq_pos_of_ne_zero nonzeroAtX).trans_le (maximum x insideX)
  have nonzeroAtV : Ψ v ≠ 0 := by
    intro zero
    simp [zero] at positiveMaximum
  have inside : v ∈ ball (0 : Space d) R := by
    have normBound : ‖v‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using closed
    simp only [mem_ball, dist_zero_right]
    by_contra outside
    have boundary : ‖v‖ = R := le_antisymm normBound (not_lt.mp outside)
    apply nonzeroAtV
    dsimp only [Ψ]
    rw [real_inner_self_eq_norm_sq, boundary]
    simp only [sub_self, zero_mul]
  have stationary (w : Space d) :
      (R ^ 2 - ⟪v, v⟫_ℝ) *
        (⟪K (J w) v v, v⟫_ℝ + 3 * ⟪K (J v) v v, w⟫_ℝ) =
      2 * φ v * ⟪v, w⟫_ℝ := by
    let γ : ℝ → Space d := fun t ↦ v + t • w
    have atZero : γ 0 = v := by simp [γ]
    have dγ : HasDerivAt γ w 0 := affine_direction_derivative v w
    have near : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ ball (0 : Space d) R := by
      have neighborhood : ball (0 : Space d) R ∈ 𝓝 (γ 0) := by
        simpa only [atZero] using isOpen_ball.mem_nhds inside
      exact dγ.continuousAt neighborhood
    have localMaximum : IsLocalMax (fun t : ℝ ↦ Ψ (γ t) ^ 2) 0 :=
      near.mono fun t ht ↦ by
        simpa only [Pi.pow_apply, atZero]
          using maximum (γ t) (ball_subset_closedBall ht)
    have dφ : HasDerivAt (φ ∘ γ)
        (⟪K (J w) v v, v⟫_ℝ + 3 * ⟪K (J v) v v, w⟫_ℝ) 0 :=
      quartic_diagonal_hasDerivAt J v w
    let δ : ℝ := (R ^ 2 - ⟪v, v⟫_ℝ) *
      (⟪K (J w) v v, v⟫_ℝ + 3 * ⟪K (J v) v v, w⟫_ℝ) -
      2 * φ v * ⟪v, w⟫_ℝ
    have dΨ : HasDerivAt (Ψ ∘ γ) δ 0 := by
      have derivative :=
        ((hasDerivAt_const 0 (R ^ 2)).sub (dγ.inner ℝ dγ)).mul dφ
      convert derivative using 1
      all_goals
        first
        | rfl
        | (funext t; rfl)
        | (try simp only [δ, Pi.sub_apply, Function.comp_apply, atZero, real_inner_comm w v]) <;> ring
    have dSquared : HasDerivAt (fun t : ℝ ↦ Ψ (γ t) ^ 2)
        (2 * Ψ v * δ) 0 := by
      convert dΨ.mul dΨ using 1
      all_goals
        first
        | rfl
        | (funext t; simp [Function.comp_apply, pow_two])
        | (try simp [Function.comp_apply, atZero, pow_two]) <;> ring
    have derivativeZero : δ = 0 :=
      (mul_eq_zero.mp (localMaximum.hasDerivAt_eq_zero dSquared)).resolve_left
        (mul_ne_zero (by norm_num) nonzeroAtV)
    exact sub_eq_zero.mp derivativeZero
  have zeroDiagonal :=
    diagonal_eq_zero_of_weighted_stationarity J quartic v
      (R ^ 2 - ⟪v, v⟫_ℝ) 2 (by norm_num) stationary
  change φ v = 0 at zeroDiagonal
  apply nonzeroAtV
  change (R ^ 2 - ⟪v, v⟫_ℝ) * φ v = 0
  simp only [zeroDiagonal, mul_zero]

end EuclideanMidpointRigidity.LinearField
end

#print axioms EuclideanMidpointRigidity.LinearField.linear_field_eq_zero
