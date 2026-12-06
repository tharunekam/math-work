import Mathlib

/-! Two coordinate arguments from the normal equations for real parts of
holomorphic cubics. The complex argument starts at the polynomial syzygy.
The real argument starts with bounded coefficients of the self-adjoint flow. -/

namespace EuclideanMidpointRigidity.HolomorphicNormalAlgebra

open Matrix

variable {ι : Type*} [Fintype ι]

/-- A transpose-symmetric summand cannot cancel a skew sandwich. -/
theorem symmetric_summand_zero (S T K : Matrix ι ι ℂ)
    (hS : S.transpose = S) (hT : T.transpose = T)
    (hK : K.transpose = -K)
    (h : S + (2 : ℂ) • (T * K * T) = 0) : S = 0 := by
  classical
  have skew : (T * K * T).transpose = -(T * K * T) := by
    simp only [Matrix.transpose_mul, hT, hK, neg_mul, mul_neg, mul_assoc]
  ext i j
  have hij := congrFun (congrFun h i) j
  have hji := congrFun (congrFun h j) i
  have hsij := congrFun (congrFun hS i) j
  have hkij := congrFun (congrFun skew i) j
  change S j i = S i j at hsij
  change (T * K * T) j i = -(T * K * T) i j at hkij
  change S i j + 2 * (T * K * T) i j = 0 at hij
  change S j i + 2 * (T * K * T) j i = 0 at hji
  rw [hsij, hkij] at hji
  change S i j = 0
  linear_combination (1/2 : ℂ) * hij + (1/2 : ℂ) * hji

/-- Full support kills a skew endomorphism in the cubic gradient syzygy.
Polarization gives the derivative without any regularity assumption. -/
theorem skew_zero_of_gradient_syzygy
    (T : (ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ) (K : Matrix ι ι ℂ)
    (slices : ∀ x, (T x).transpose = T x)
    (comm : ∀ x y, (T x).mulVec y = (T y).mulVec x)
    (radical : ∀ x, T x = 0 → x = 0)
    (span : Submodule.span ℂ (Set.range (fun z ↦ (T z).mulVec z)) = ⊤)
    (skew : K.transpose = -K)
    (syzygy : ∀ z, (T z).mulVec (K.mulVec ((T z).mulVec z)) = 0) :
    K = 0 := by
  classical
  have polar (z y : ι → ℂ) :
      (T y).mulVec (K.mulVec ((T z).mulVec z)) +
      (2 : ℂ) • (T z).mulVec (K.mulVec ((T z).mulVec y)) = 0 := by
    calc
      _ = (1/2 : ℂ) •
          ((T (z+y)).mulVec (K.mulVec ((T (z+y)).mulVec (z+y))) -
           (T (z-y)).mulVec (K.mulVec ((T (z-y)).mulVec (z-y))) -
           (2 : ℂ) • (T y).mulVec (K.mulVec ((T y).mulVec y))) := by
            simp only [map_add, map_sub, Matrix.add_mulVec, Matrix.sub_mulVec,
              Matrix.mulVec_add, Matrix.mulVec_sub, comm y z]
            module
      _ = 0 := by simp only [syzygy, smul_zero, sub_zero]
  have on_gradient (z : ι → ℂ) : K.mulVec ((T z).mulVec z) = 0 := by
    apply radical
    apply symmetric_summand_zero _ (T z) K (slices _) (slices z) skew
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, comm _ y]
    exact polar z y
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.zero_mulVec]
  have hv : v ∈ Submodule.span ℂ (Set.range (fun z ↦ (T z).mulVec z)) := by
    rw [span]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact on_gradient z
  | zero => exact Matrix.mulVec_zero K
  | add x y hx hy ix iy => simp only [Matrix.mulVec_add, ix, iy, add_zero]
  | smul a x hx ix => simp only [Matrix.mulVec_smul, ix, smul_zero]

/-- The weight of a nonzero coefficient on a bounded exponential orbit is zero. -/
theorem exponent_zero_of_bounded {r a : ℝ} (ha : a ≠ 0)
    (bound : ∃ B : ℝ, ∀ t : ℝ, |Real.exp (t*r)*a| ≤ B) : r = 0 := by
  by_contra hr
  obtain ⟨B, hB⟩ := bound
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hB' : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hp : 0 < (B + |a|) / |a| := div_pos (by linarith) ha'
  have impossible := hB (Real.log ((B + |a|) / |a|) / r)
  rw [div_mul_cancel₀ _ hr, Real.exp_log hp, abs_mul, abs_of_pos hp,
    div_mul_cancel₀ _ ha'.ne'] at impossible
  linarith

/-- In a real eigenbasis the three pair weights at a nonzero symmetric cubic
coefficient vanish. Full support eliminates every eigenvalue. -/
theorem eigenvalues_zero_of_bounded_cubic {α : Type*} (weight : α → ℝ)
    (c : α → α → α → ℝ) (cycle : ∀ i j k, c i j k = c j k i)
    (support : ∀ i, ∃ j k, c i j k ≠ 0)
    (bound : ∀ i j k, ∃ B : ℝ, ∀ t : ℝ,
      |Real.exp (t*(weight i + weight j))*c i j k| ≤ B) :
    ∀ i, weight i = 0 := by
  intro i
  obtain ⟨j, k, h⟩ := support i
  have h' : c j k i ≠ 0 := by rwa [← cycle i j k]
  have h'' : c k i j ≠ 0 := by rwa [← cycle j k i]
  have ij := exponent_zero_of_bounded h (bound i j k)
  have jk := exponent_zero_of_bounded h' (bound j k i)
  have ki := exponent_zero_of_bounded h'' (bound k i j)
  linarith

end EuclideanMidpointRigidity.HolomorphicNormalAlgebra
