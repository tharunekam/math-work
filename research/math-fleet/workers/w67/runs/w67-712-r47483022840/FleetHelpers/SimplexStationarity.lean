import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FleetHelpers.SimplexStationarity

open Finset

/-- A cubic cannot have a strictly positive linear term at a one-sided
maximum at zero. The proof uses a single explicit sufficiently small step. -/
theorem linear_nonpos (a b c : ℝ)
    (upper : ∀ t : ℝ, 0 < t → t ≤ 1 → t*(a+t*b+t^2*c) ≤ 0) : a ≤ 0 := by
  by_contra! apos
  let M := a+|b|+|c|+1
  have mp : 0 < M := by dsimp only [M]; linarith [abs_nonneg b,abs_nonneg c]
  let t := a/(2*M)
  have den : 0 < 2*M := by linarith
  have tp : 0 < t := div_pos apos den
  have small : t ≤ 1 := (div_le_one den).mpr (by dsimp only [M]; linarith [abs_nonneg b,abs_nonneg c])
  have cross : t*(2*M) = a := div_mul_cancel₀ _ den.ne'
  have largeM : |b|+|c| ≤ M := by dsimp only [M]; linarith
  have smallError : t*(|b|+|c|) ≤ a/2 := by
    have h := mul_le_mul_of_nonneg_left largeM tp.le
    linarith only [h,cross]
  have sq : t^2 ≤ t := by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr small)]
  have linearB := mul_le_mul_of_nonneg_left (neg_abs_le b) tp.le
  have quadraticC := mul_le_mul_of_nonneg_left (neg_abs_le c) (sq_nonneg t)
  have errorC := mul_le_mul_of_nonneg_right sq (abs_nonneg c)
  have gain : 0 < a+t*b+t^2*c := by
    linarith only [apos,smallError,linearB,quadraticC,errorC]
  exact (not_lt_of_ge (upper t tp small)) (mul_pos tp gain)

variable {I : Type*} [Fintype I]

/-- The ordered tensor expression, matching the score normalisation without
factorials. No sign assumption is made on the tensor entries. -/
def moment (A : I → I → I → ℝ) (x y z : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (x i*y j*z k)*A i j k

def conditional (A : I → I → I → ℝ) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, ∑ k, (x j*x k)*A i j k

private theorem swap_first (A : I → I → I → ℝ) (sym : ∀ i j k, A i j k = A j i k)
    (x y z : I → ℝ) : moment A x y z = moment A y x z := by
  unfold moment
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [sym j i k]
  ring

private theorem swap_last (A : I → I → I → ℝ) (sym : ∀ i j k, A i j k = A i k j)
    (x y z : I → ℝ) : moment A x y z = moment A x z y := by
  unfold moment
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [sym i k j]
  ring

private theorem expansion (A : I → I → I → ℝ) (x h : I → ℝ) (t : ℝ) :
    moment A (fun i => x i+t*h i) (fun i => x i+t*h i) (fun i => x i+t*h i) =
      moment A x x x +
      t*((moment A h x x+moment A x h x+moment A x x h) +
      t*(moment A x h h+moment A h x h+moment A h h x) + t^2*moment A h h h) := by
  unfold moment
  simp only [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

private theorem weighted (A : I → I → I → ℝ) (x : I → ℝ) :
    (∑ j, x j*conditional A x j) = moment A x x x := by
  unfold conditional moment
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

/-- Every slice at a simplex maximizer is at most the score, including
coordinates whose weight vanishes. -/
theorem conditional_le (A : I → I → I → ℝ) (s12 : ∀ i j k, A i j k = A j i k)
    (s23 : ∀ i j k, A i j k = A i k j) (x : I → ℝ) (nn : ∀ j, 0 ≤ x j)
    (mass : ∑ j, x j = 1)
    (maximal : ∀ y : I → ℝ, (∀ j, 0 ≤ y j) → (∑ j, y j) = 1 →
      moment A y y y ≤ moment A x x x) (i : I) : conditional A x i ≤ moment A x x x := by
  classical
  let e (j : I) : ℝ := if j=i then 1 else 0
  let h (j : I) := e j-x j
  have pure : moment A e x x = conditional A x i := by
    unfold moment conditional
    rw [sum_eq_single i]
    · simp [e]
    · intro j _ hj
      simp [e,hj]
    · simp
  have first : moment A h x x = conditional A x i - moment A x x x := by
    rw [← pure]
    unfold moment
    simp only [← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    dsimp only [h]
    ring
  have exchange := swap_first A s12 x h x
  have exchange' := (swap_last A s23 x x h).trans exchange
  have massH : ∑ j, h j = 0 := by simp [h,e,sum_sub_distrib,mass]
  have coeff := linear_nonpos (moment A h x x+moment A x h x+moment A x x h)
    (moment A x h h+moment A h x h+moment A h h x) (moment A h h h) (by
      intro t ht ht1
      let y (j : I) := x j+t*h j
      have yes (j : I) : 0 ≤ y j := by
        have en : 0 ≤ e j := by dsimp only [e]; split <;> norm_num
        calc
          0 ≤ (1-t)*x j+t*e j := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (nn j)) (mul_nonneg ht.le en)
          _ = y j := by dsimp only [y,h]; ring
      have full : ∑ j, y j = 1 := by
        simp only [y,sum_add_distrib,← mul_sum,mass,massH,mul_zero,add_zero]
      have main := maximal y yes full
      change moment A (fun j => x j+t*h j) (fun j => x j+t*h j) (fun j => x j+t*h j) ≤ _ at main
      rw [expansion] at main
      linarith only [main])
  linarith only [coeff,first,exchange,exchange']

/-- On positive support the stationary slice is exactly the score. Other
coordinates may be zero. -/
theorem conditional_eq (A : I → I → I → ℝ) (s12 : ∀ i j k, A i j k = A j i k)
    (s23 : ∀ i j k, A i j k = A i k j) (x : I → ℝ) (nn : ∀ j, 0 ≤ x j)
    (mass : ∑ j, x j = 1)
    (maximal : ∀ y : I → ℝ, (∀ j, 0 ≤ y j) → (∑ j, y j) = 1 →
      moment A y y y ≤ moment A x x x) (i : I) (positive : 0 < x i) :
    conditional A x i = moment A x x x := by
  classical
  let D := moment A x x x
  have bound (j : I) : conditional A x j ≤ D := conditional_le A s12 s23 x nn mass maximal j
  have zero : (∑ j, x j*(D-conditional A x j)) = 0 := calc
    _ = (∑ j, x j)*D-∑ j, x j*conditional A x j := by
      rw [sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [mass,weighted,one_mul]; exact sub_self _
  have nonneg (j : I) : 0 ≤ x j*(D-conditional A x j) :=
    mul_nonneg (nn j) (sub_nonneg.mpr (bound j))
  have term := single_le_sum (f := fun j => x j*(D-conditional A x j)) (fun j _ => nonneg j) (mem_univ i)
  rw [zero] at term
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm term (nonneg i))).resolve_left positive.ne')).symm

#print axioms conditional_le
#print axioms conditional_eq
end FleetHelpers.SimplexStationarity
