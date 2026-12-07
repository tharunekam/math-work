import Mathlib

/-! Scalar lemmas for a conditional strengthening of physical two-prime selection. -/
namespace MO364725.Resume.TransferRankNineteen

theorem cross_zero_of_support (a b c d : ℤ)
    (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    (hc : c = -1 ∨ c = 0 ∨ c = 1) (hd : d = -1 ∨ d = 0 ∨ d = 1)
    (hz : c = 0 ↔ d = 0) (hm : |a*d-b*c| ≤ 1) :
    a*d = b*c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    norm_num at *

theorem same_support_columns {ι : Type*} (a b : ι → ℤ) (i : ι)
    (ha : ∀ j, a j = -1 ∨ a j = 0 ∨ a j = 1)
    (hb : ∀ j, b j = -1 ∨ b j = 0 ∨ b j = 1)
    (ha0 : a i = -1 ∨ a i = 1) (hb0 : b i = -1 ∨ b i = 1)
    (hz : ∀ j, a j = 0 ↔ b j = 0)
    (hm : ∀ j, |a i*b j-b i*a j| ≤ 1) :
    (∀ j, a j = b j) ∨ (∀ j, a j = -b j) := by
  have hcross : ∀ j, a i*b j = b i*a j := fun j =>
    cross_zero_of_support (a i) (b i) (a j) (b j)
      ha0 hb0 (ha j) (hb j) (hz j) (hm j)
  rcases ha0 with h | h <;> rcases hb0 with h' | h'
  · left
    intro j
    have hj := hcross j
    rw [h,h'] at hj
    linarith
  · right
    intro j
    have hj := hcross j
    rw [h,h'] at hj
    linarith
  · right
    intro j
    have hj := hcross j
    rw [h,h'] at hj
    linarith
  · left
    intro j
    have hj := hcross j
    rw [h,h'] at hj
    linarith

theorem two_by_two_bound (x y z w : ℤ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
    |x*y-z*w| ≤ 2 := by
  rcases abs_le.mp hx with ⟨hlx, hux⟩
  rcases abs_le.mp hy with ⟨hly, huy⟩
  rcases abs_le.mp hz with ⟨hlz, huz⟩
  rcases abs_le.mp hw with ⟨hlw, huw⟩
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    interval_cases w <;> norm_num

theorem three_pivot_identity (a b c d e f g h i : ℤ) :
    a*(a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) =
    (a*e-b*d)*(a*i-c*g)-(a*f-c*d)*(a*h-b*g) := by ring

theorem unit_pivot_three_bound (a b c d e f g h i : ℤ)
    (ha : a = -1 ∨ a = 1)
    (h1 : |a*e-b*d| ≤ 1) (h2 : |a*i-c*g| ≤ 1)
    (h3 : |a*f-c*d| ≤ 1) (h4 : |a*h-b*g| ≤ 1) :
    |a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)| ≤ 2 := by
  have H := two_by_two_bound _ _ _ _ h1 h2 h3 h4
  rw [← three_pivot_identity a b c d e f g h i, abs_mul] at H
  have hu : |a| = 1 := by rcases ha with h' | h' <;> norm_num [h']
  simpa [hu] using H

theorem failed_cut_wide (w d1 d2 : ℕ)
    (h1 : d1+2 ≤ w) (h2 : d2+2 ≤ w) (hf : w < d1+d2) :
    5 ≤ w := by omega

theorem failed_cut_deep (w d1 d2 : ℕ)
    (h1 : d1+3 ≤ w) (h2 : d2+3 ≤ w) (hf : w < d1+d2) :
    4 ≤ d1 ∧ 4 ≤ d2 := by omega

theorem two_prime_cut_threshold (r b c B C : ℕ)
    (hb : B ≤ b+4) (hc : C ≤ c+4)
    (hr : r+8 ≤ B+C) :
    r ≤ b+c := by omega

theorem binary_pattern_capacity {ι : Type*} [Fintype ι]
    (f : ι → Bool × Bool) (hi : Function.Injective f)
    (hn : ∀ i, f i ≠ (false,false)) : Fintype.card ι ≤ 3 := by
  let g : ι → {p : Bool × Bool // p ≠ (false,false)} := fun i => ⟨f i, hn i⟩
  have hg : Function.Injective g := by
    intro i j h
    exact hi (congrArg Subtype.val h)
  have hc := Fintype.card_le_of_injective g hg
  have ht : Fintype.card {p : Bool × Bool // p ≠ (false,false)} = 3 := by decide
  omega

end MO364725.Resume.TransferRankNineteen
