import RealBoxProbabilityJensen
import FiniteFourierCubeSeed

open Finset
open scoped BigOperators

namespace E138Regularity.Higher

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def originalTrueCube (n : ℕ) (f : G → ℝ) : ℝ :=
  𝔼 a : G, 𝔼 h : Fin n → G, ∏ v : Fin n → Bool, f (a+∑ i, if v i then h i else 0)

/-- The extra uniformly averaged physical anchor turns independent endpoint pairs into the
original starting point and increments by translations only. This even holds in degree zero. -/
theorem anchored_real_boxes_equal_true_cube (n : ℕ) (f : G → ℝ) :
    (𝔼 a : G, realBox (fun _ : Fin n → Bool => fun y : Fin n → G => f (a+∑ i, y i))) =
      originalTrueCube n f := by
  classical
  let term (a : G) (l r : Fin n → G) := ∏ v : Fin n → Bool, f (a+∑ i, endpointTuple v l r i)
  let cube (a : G) (h : Fin n → G) := ∏ v : Fin n → Bool, f (a+∑ i, if v i then h i else 0)
  have translate (a : G) (l h : Fin n → G) : term a l (h+l) = cube (a + ∑ i, l i) h := by
    apply Finset.prod_congr rfl
    intro v _
    apply congrArg f
    rw [add_assoc, ← Finset.sum_add_distrib]
    apply congrArg (a+·)
    apply Finset.sum_congr rfl
    intro i _
    cases bit : v i <;> simp [endpointTuple,bit,add_comm]
  have increments (a : G) (l : Fin n → G) : (𝔼 r : Fin n → G, term a l r) =
      𝔼 h : Fin n → G, cube (a+∑ i, l i) h := calc
    _ = 𝔼 h : Fin n → G, term a l (h+l) :=
      (Fintype.expect_equiv (Equiv.addRight l) _ _ (fun _ => rfl)).symm
    _ = _ := Finset.expect_congr rfl fun h _ => translate a l h
  change (𝔼 a : G, 𝔼 e : (Fin n → G) × (Fin n → G), term a e.1 e.2) =
    𝔼 a : G, 𝔼 h : Fin n → G, cube a h
  calc
    _ = 𝔼 e : (Fin n → G) × (Fin n → G), 𝔼 a : G, term a e.1 e.2 := Finset.expect_comm _ _ _
    _ = 𝔼 l : Fin n → G, 𝔼 r : Fin n → G, 𝔼 a : G, term a l r :=
      OMA.FiniteFourierCubes.expect_pair _
    _ = 𝔼 _l : Fin n → G, 𝔼 a : G, 𝔼 h : Fin n → G, cube a h := by
      apply Finset.expect_congr rfl
      intro l _
      rw [Finset.expect_comm]
      simp_rw [increments]
      exact Fintype.expect_equiv (Equiv.addRight (∑ i, l i)) _ _ (fun _ => rfl)
    _ = _ := Fintype.expect_const _

/-- Finite Jensen for the actual normalized Gowers cube, without independent-site hypotheses.
This applies directly to empirically centered random indicator functions. -/
theorem genuine_true_cube_probability_jensen {Ω : Type*} [Fintype Ω] (k : ℕ)
    (w : Ω → ℝ) (nonneg : ∀ z, 0 ≤ w z) (total : ∑ z, w z = 1) (f : Ω → G → ℝ) :
    originalTrueCube (k+1) (fun x => ∑ z, w z*f z x) ≤
      ∑ z, w z * originalTrueCube (k+1) (f z) := by
  rw [← anchored_real_boxes_equal_true_cube]
  calc
    _ ≤ 𝔼 a : G, ∑ z, w z*realBox (fun _ : Fin (k+1) → Bool =>
        fun y : Fin (k+1) → G => f z (a+∑ i, y i)) := by
      apply Finset.expect_le_expect
      intro a _
      exact real_box_probability_jensen k w nonneg total (fun z y => f z (a+∑ i, y i))
    _ = _ := by
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.mul_expect,anchored_real_boxes_equal_true_cube]

/-- The original pointwise barycenter commutes exactly with the random empirical subtraction. -/
theorem empirical_centering_barycenter {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (bit : Ω → G → ℝ) (x : G) :
    (∑ z, w z * (bit z x - 𝔼 y : G, bit z y)) =
      (∑ z, w z * bit z x) - 𝔼 y : G, ∑ z, w z * bit z y := by
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_expect,Finset.expect_sum_comm]

/-- The direct empirical-indicator result uses the same single outcome at every corner.
Only the pointwise site marginals enter this assertion. -/
theorem zero_loss_true_centered_indicator_cube {Ω : Type*} [Fintype Ω] (k : ℕ)
    (w : Ω → ℝ) (nonneg : ∀ z, 0 ≤ w z) (total : ∑ z, w z = 1)
    (bit : Ω → G → ℝ) (F : G → ℝ)
    (marginals : ∀ x, (∑ z, w z * bit z x) - 𝔼 y : G, ∑ z, w z * bit z y = F x) :
    originalTrueCube (k+1) F ≤
      ∑ z, w z * originalTrueCube (k+1) (fun x => bit z x - 𝔼 y : G, bit z y) := by
  have mean : (fun x => ∑ z, w z * (bit z x - 𝔼 y : G, bit z y)) = F := by
    funext x
    exact (empirical_centering_barycenter w bit x).trans (marginals x)
  rw [← mean]
  exact genuine_true_cube_probability_jensen k w nonneg total (fun z x => bit z x - 𝔼 y : G, bit z y)

end E138Regularity.Higher
