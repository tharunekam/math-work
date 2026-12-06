import Mathlib

/- Draft: discrete comparison and score transfer only. No compiler receipt. -/
namespace W13NondyadicSmoothSuccessors

theorem discrete_cap (q p b B h : ℕ)
    (hq : 2 ≤ q) (hB : 1 ≤ B) (hqcap : q ≤ 2^b)
    (hpcap : p ≤ q^B) (hh : b*B+3 ≤ h^2) :
    2*q+2+2*p < 2^(h^2) := by
  have hqB : q ≤ q^B := by
    calc
      q = q^1 := by simp
      _ ≤ q^B := by gcongr
  have hpB : 1 ≤ q^B := by omega
  have hcap : q^B ≤ 2^(b*B) := by
    calc
      q^B ≤ (2^b)^B := by gcongr
      _ = 2^(b*B) := by rw [pow_mul]
  have hlarge : 8*2^(b*B) ≤ 2^(h^2) := by
    calc
      8*2^(b*B) = 2^(b*B+3) := by rw [pow_add]; norm_num; ring
      _ ≤ 2^(h^2) := by gcongr
  omega

theorem two_sided_scores (r q p dminus dplus C : ℕ)
    (hr : 2*p < r) (hp : 0 < p) (hpq : p < q)
    (hminus : C ≤ dminus) (hplus : C ≤ dplus)
    (hC : 2*q+2+2*p < C) :
    r-2*p+dminus > r+2*q+2 ∧
    r < r+2*p ∧ r+2*p < r+2*q ∧
    r+2*p+dplus > r+2*q+2 := by omega

theorem concrete_budget : (2:ℕ)^28 > 2*85765681+2+2*3063059 ∧
    2*3063059 < (2:ℕ)*85765681 := by norm_num

#print axioms discrete_cap
#print axioms two_sided_scores
#print axioms concrete_budget

end W13NondyadicSmoothSuccessors
