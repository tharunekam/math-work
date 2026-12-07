import Mathlib

namespace FleetHelpers.SquareMiddlePrice

theorem selected_face_cap (x y b za zb : ℝ) (ha : 4*x*y ≤ 3*za)
    (hb : 4*x*b ≤ 3*zb) (hz : 2*(za+zb) < 1) :
    8*x*(y+b) < 3 := by nlinarith

theorem heavy_face_excluded (s x y b : ℝ) (hs : 0 ≤ s)
    (hx : s ≤ x) (hy : s ≤ y) (hb : s ≤ b) (ht : 3 ≤ 16*s^2)
    (hc : 8*x*(y+b) < 3) : False := by
  have hxy := mul_le_mul hx hy hs (le_trans hs hx)
  have hxb := mul_le_mul hx hb hs (le_trans hs hx)
  nlinarith

theorem threshold_edge (p q l k : ℝ) (hq : 0 ≤ q) (hp : p ≤ l)
    (hedge : k < p*q) : k < l*q :=
  lt_of_lt_of_le hedge (mul_le_mul_of_nonneg_right hp hq)

theorem side_imbalance (p q e : ℝ) (hp : p ≤ q) (he : e ≤ p+q)
    (hh : 8*min p q ≤ 3*e) : 5*p ≤ 3*q := by
  rw [min_eq_left hp] at hh
  linarith

theorem rectangle_cover {ι κ : Type*} (p c : Set ι) (q d : Set κ)
    (h : ∀ i ∈ p, ∀ j ∈ q, i ∈ c ∨ j ∈ d) : p ⊆ c ∨ q ⊆ d := by
  classical
  by_cases hp : p ⊆ c
  · exact Or.inl hp
  · right
    have ex : ∃ i, i ∈ p ∧ i ∉ c := by
      by_contra hn
      apply hp
      intro i hi
      by_contra hc
      exact hn ⟨i, hi, hc⟩
    obtain ⟨i, hi, hc⟩ := ex
    intro j hj
    exact (h i hi j hj).resolve_left hc

theorem threshold_subsets {ι κ : Type*} (p c : Set ι) (q d : Set κ)
    (w : ι → ℝ) (v : κ → ℝ) (k : ℝ) (x : ι) (hx : x ∈ p) (hc : x ∉ c)
    (hmax : ∀ i ∈ p, i ∉ c → w i ≤ w x)
    (hcover : ∀ i ∈ p, ∀ j ∈ q, k < w i * v j → i ∈ c ∨ j ∈ d) :
    {i | i ∈ p ∧ w x < w i} ⊆ c ∧ {j | j ∈ q ∧ k < w x * v j} ⊆ d := by
  classical
  constructor
  · intro i hi
    obtain ⟨hp, hw⟩ := hi
    by_contra hbad
    exact (not_lt_of_ge (hmax i hp hbad)) hw
  · intro j hj
    obtain ⟨hq, hk⟩ := hj
    exact (hcover x hx j hq hk).resolve_left hc

end FleetHelpers.SquareMiddlePrice
