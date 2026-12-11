import Mathlib

namespace Fleet661

theorem maskSignature_sum (k l K L : ℤ) :
    (min l L - max k K) + (min k K - max l L) =
      -(|k-K| + |l-L|) := by
  rcases le_total k K with hk | hk <;> rcases le_total l L with hl | hl
  · rw [min_eq_left hl, max_eq_right hk, min_eq_left hk, max_eq_right hl,
        abs_of_nonpos (sub_nonpos.mpr hk), abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · rw [min_eq_right hl, max_eq_right hk, min_eq_left hk, max_eq_left hl,
        abs_of_nonpos (sub_nonpos.mpr hk), abs_of_nonneg (sub_nonneg.mpr hl)]
    ring
  · rw [min_eq_left hl, max_eq_left hk, min_eq_right hk, max_eq_right hl,
        abs_of_nonneg (sub_nonneg.mpr hk), abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  · rw [min_eq_right hl, max_eq_left hk, min_eq_right hk, max_eq_left hl,
        abs_of_nonneg (sub_nonneg.mpr hk), abs_of_nonneg (sub_nonneg.mpr hl)]
    ring

theorem maskSignature_diff (k l K L : ℤ) :
    (min l L - max k K) - (min k K - max l L) = (l-k)+(L-K) := by
  rcases le_total k K with hk | hk <;> rcases le_total l L with hl | hl
  · rw [min_eq_left hl, max_eq_right hk, min_eq_left hk, max_eq_right hl]
    ring
  · rw [min_eq_right hl, max_eq_right hk, min_eq_left hk, max_eq_left hl]
    ring
  · rw [min_eq_left hl, max_eq_left hk, min_eq_right hk, max_eq_right hl]
    ring
  · rw [min_eq_right hl, max_eq_left hk, min_eq_right hk, max_eq_left hl]
    ring

theorem maskSignature_strict_ne_equal (x y e f : ℤ)
    (h : x+y ≤ -2) (he : 0 ≤ e+f) : (x,y) ≠ (e,f) := by
  intro hEq
  have h₁ := congrArg Prod.fst hEq
  have h₂ := congrArg Prod.snd hEq
  change x = e at h₁
  change y = f at h₂
  omega

theorem maskSignature_triangle (a b X Y : ℤ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hs : X+Y ≤ a+b-2) :
    ∃ k K l L : ℤ, 0 ≤ k ∧ k < K ∧ K ≤ a ∧ 0 ≤ l ∧ l < L ∧ L ≤ b ∧
      l-K = X-a ∧ k-L = Y-b := by
  refine ⟨min Y (a-1), a-X+min X (b-1), min X (b-1), b-Y+min Y (a-1), ?_⟩
  rcases le_total X (b-1) with hX | hX <;> rcases le_total Y (a-1) with hY | hY
  · simp only [min_eq_left hX, min_eq_left hY]
    omega
  · simp only [min_eq_left hX, min_eq_right hY]
    omega
  · simp only [min_eq_right hX, min_eq_left hY]
    omega
  · simp only [min_eq_right hX, min_eq_right hY]
    omega

end Fleet661
