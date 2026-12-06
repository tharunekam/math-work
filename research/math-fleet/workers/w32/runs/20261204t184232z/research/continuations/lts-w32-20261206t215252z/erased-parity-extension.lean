import FormalConjectures.ErdosProblems.«661»

namespace Fleet661

theorem erased_parity_zero_observed (x y z : Bool)
    (hpar : ((if x then 1 else 0) + (if y then 1 else 0) +
      (if z then 1 else 0) : ℕ) % 2 = 0)
    (hsmall : ((if x then 1 else 0) + (if y then 1 else 0) +
      (if z then 1 else 0) : ℕ) ≤ 1) :
    x = false ∧ y = false ∧ z = false := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem erased_parity_one_observed (y z : Bool)
    (hpar : (1 + (if y then 1 else 0) + (if z then 1 else 0) : ℕ) % 2 = 0) :
    y ≠ z := by
  cases y <;> cases z <;> simp_all

theorem erased_parity_two_observed (z : Bool)
    (hpar : (2 + (if z then 1 else 0) : ℕ) % 2 = 0) : z = false := by
  cases z <;> simp_all

theorem erased_positive_radial_unique (b c t s : ℝ)
    (hb : 0 < b) (hc : 0 < c) (hs : 0 ≤ s)
    (h₁ : b^2 - 2*t*b = s) (h₂ : c^2 - 2*t*c = s) : b = c := by
  have hb' : 0 ≤ b - 2*t := by
    by_contra! hbad
    have hneg := mul_neg_of_pos_of_neg hb hbad
    nlinarith only [hneg, h₁, hs]
  have hfac : (b-c)*(b+c-2*t) = 0 := by
    nlinarith only [h₁, h₂]
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · linarith

end Fleet661
