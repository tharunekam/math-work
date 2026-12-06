import Mathlib

/-! Conditional finite incidence arithmetic for small coverage at order seventeen.
The geometric kernel construction is recorded separately. -/
namespace MO364725.Resume.SeventeenSmallCoverage

theorem coverage_budget (c e u : ℕ) (hc : c = 8 ∨ c = 9)
    (he : 16 ≤ e) (h : e + u = 2*c) :
    u ≤ 2 ∧ (c = 8 → e = 16 ∧ u = 0) := by
  omega

theorem small_group_needs_two (n a d : ℕ)
    (hn : (n = 1 ∧ a = 0) ∨ (n = 2 ∧ a ≤ 1))
    (hdeg : 2*n ≤ 2*a+d) : 2 ≤ d := by
  omega

theorem two_four_groups_have_clean (a b d₁ d₂ : ℕ)
    (h₁ : 8 ≤ 2*a+d₁) (h₂ : 8 ≤ 2*b+d₂)
    (hd : d₁+d₂ ≤ 2) (hc : a+b+d₁+d₂ ≤ 9) :
    d₁ = 0 ∨ d₂ = 0 := by
  omega

theorem residual_partition (n₁ n₂ n₃ n₄ ds df : ℕ)
    (hn : n₁+2*n₂+3*n₃+4*n₄ = 8)
    (hs : 2*(n₁+n₂) ≤ ds) (hf : n₄ ≤ df)
    (hd : ds+df ≤ 2) (hfour : n₄ ≠ 2) :
    n₁ = 0 ∧ n₂ = 1 ∧ n₃ = 2 ∧ n₄ = 0 ∧ ds = 2 ∧ df = 0 := by
  omega

theorem triple_pair_edges (a b p d₁ d₂ dp : ℕ)
    (ha : a ≤ 3) (hb : b ≤ 3) (hp : p ≤ 1)
    (hd : d₁+d₂+dp ≤ 2)
    (h₁ : 6 ≤ 2*a+d₁) (h₂ : 6 ≤ 2*b+d₂)
    (h₃ : 4 ≤ 2*p+dp) :
    a = 3 ∧ b = 3 ∧ p = 1 ∧ d₁ = 0 ∧ d₂ = 0 ∧ dp = 2 := by
  omega

theorem pair_membership (x y z : ℕ)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (h : x+y+z = 2) : (z = 1 ↔ x+y = 1) := by
  omega

end MO364725.Resume.SeventeenSmallCoverage
