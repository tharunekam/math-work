import Mathlib

/-! Kernel-certificate helpers for the saturated order-sixteen case.
The identification of the physical five columns is an ordinary mathematical argument. -/
namespace MO364725.Resume.SixteenSaturation

theorem cycle_profile (t u : ℕ) (h : 3*t + 4*u = 8) : t = 0 ∧ u = 2 := by
  omega

theorem row_sum_cancel {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ)
    (h : f = 0 ∨ ∃ i j : ι, ∃ a : ℤ,
      f = fun k => (if k = i then a else 0) - (if k = j then a else 0)) :
    ∑ k, f k = 0 := by
  rcases h with h | ⟨i, j, a, h⟩
  · simp [h]
  · simp [h, Finset.sum_sub_distrib]

theorem signed_kernel_certificate {R C : Type*} [Fintype C] [DecidableEq C]
    (A : Matrix R C ℤ) (v : C → ℤ) (c₀ : C) (hv : v c₀ = 1)
    (h : ∀ r, (fun k => A r k * v k) = 0 ∨ ∃ i j : C, ∃ a : ℤ,
      (fun k => A r k * v k) =
        fun k => (if k = i then a else 0) - (if k = j then a else 0)) :
    v ≠ 0 ∧ A.mulVec v = 0 := by
  constructor
  · intro hz
    have he := congrFun hz c₀
    simp [hv] at he
  · funext r
    change (∑ k, A r k * v k) = 0
    exact row_sum_cancel _ (h r)

#print axioms cycle_profile
#print axioms row_sum_cancel
#print axioms signed_kernel_certificate
end MO364725.Resume.SixteenSaturation
