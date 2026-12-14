import Mathlib

namespace W32WideStrips

theorem transfer_square (a b : ℤ) (h : b + 2 ≤ a) :
    (a-1)^2+(b+1)^2 < a^2+b^2 := by
  nlinarith

theorem transfer_choose_twice (a b : ℤ) (h : b + 2 ≤ a) :
    (a-1)*(a-2)+(b+1)*b < a*(a-1)+b*(b-1) := by
  nlinarith

theorem transfer_product (a b : ℤ) (h : b + 2 ≤ a) :
    a*b < (a-1)*(b+1) := by
  nlinarith

theorem uniform_sieve_cap (k W L q : ℝ)
    (hk : 0 ≤ k) (hW : 0 < W) (hq : 0 < q)
    (hm : 4*q*L ≤ W)
    (hs : k * (W - 2*q*L) ≤ 2*q*W) :
    k ≤ 4*q := by
  by_contra! h
  have h₁ : 0 ≤ k * (W - 4*q*L) :=
    mul_nonneg hk (sub_nonneg.mpr hm)
  have h₂ : 0 < (k - 4*q)*W :=
    mul_pos (sub_pos.mpr h) hW
  nlinarith

theorem energy_lower (m n q K : ℝ)
    (hm : 0 < m) (hn : 1 ≤ n) (hq : 0 ≤ q)
    (hmn : m ≤ n) (hK : 0 ≤ K)
    (h : m*n ≤ K*(m+4*q*(n-1))) :
    m ≤ K*(1+4*q) := by
  have h₁ : m+4*q*(n-1) ≤ n*(1+4*q) := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hK
  have hp : 0 < n := by linarith
  by_contra! hc
  have h₃ := mul_lt_mul_of_pos_right hc hp
  nlinarith

def witnessA : Finset (ℤ × ℤ) := {(0,0),(1,0)}
def witnessB : Finset (ℤ × ℤ) := {(0,1),(-1,-1)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

theorem witness_palette :
    witnessA.card = 2 ∧ witnessB.card = 2 ∧ Disjoint witnessA witnessB ∧
    (witnessA.product witnessB).image (fun z => sq z.1 z.2) = {1,3} := by
  decide

theorem witness_integer_cap : (7*13*19*31*37 : ℕ) > 70*35*35 := by decide

end W32WideStrips
