import Mathlib

namespace W9061577.RatioThreeTorsion.OrderBridge

private theorem annihilate_multiple {G : Type*} [AddCommGroup G] {P : G} {n : ℕ}
    (h : addOrderOf P = n) (a b : ℤ) (hn : (n : ℤ) ∣ a) : a • (b • P) = 0 := by
  rw [← mul_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero, h]
  exact dvd_mul_of_dvd_left hn b

/-- The two admissible order lists cannot arise from the same odd-index rational basis. -/
theorem incompatible {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (Q A B T : G) (Q' A' B' T' : H) (d m n k : ℤ) (hd : Odd d)
    (eq23 : d • Q = m • A + n • B + k • T)
    (eq71 : d • Q' = m • A' + n • B' + k • T')
    (a23 : addOrderOf A=12) (b23 : addOrderOf B=3) (c23 : addOrderOf T=3)
    (a71 : addOrderOf A'=4) (b71 : addOrderOf B'=1) (c71 : addOrderOf T'=3)
    (q23 : addOrderOf Q=3 ∨ addOrderOf Q=24)
    (q71 : addOrderOf Q'=12 ∨ addOrderOf Q'=36 ∨ addOrderOf Q'=72) : False := by
  obtain ⟨e,he⟩ := hd
  have h12 : (12*d) • Q=0 := by
    rw [mul_smul, eq23, smul_add, smul_add,
      annihilate_multiple a23 12 m (by norm_num),
      annihilate_multiple b23 12 n (by norm_num),
      annihilate_multiple c23 12 k (by norm_num), zero_add, zero_add]
  have h3 : (3 : ℤ) • Q=0 := by
    rcases q23 with h|h
    · rw [← addOrderOf_dvd_iff_zsmul_eq_zero, h]
      norm_num
    · rw [← addOrderOf_dvd_iff_zsmul_eq_zero, h] at h12
      norm_num at h12
      omega
  have hm : (3 : ℤ) • (m • A)=0 := by
    have hh : (3 : ℤ) • (d • Q)=0 := by rw [smul_comm (3 : ℤ) d Q, h3, smul_zero]
    rw [eq23, smul_add, smul_add,
      annihilate_multiple b23 3 n (by norm_num),
      annihilate_multiple c23 3 k (by norm_num), add_zero, add_zero] at hh
    exact hh
  rw [← mul_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero, a23] at hm
  norm_num at hm
  have hm4 : (4 : ℤ) ∣ m := by omega
  have hmA : m • A'=0 := by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, a71]
    exact hm4
  have h71 : (3*d) • Q'=0 := by
    rw [mul_smul, eq71, hmA, zero_add, smul_add,
      annihilate_multiple b71 3 n (by norm_num),
      annihilate_multiple c71 3 k (by norm_num), zero_add]
  rw [← addOrderOf_dvd_iff_zsmul_eq_zero] at h71
  rcases q71 with h|h|h <;> rw [h] at h71 <;> norm_num at h71 <;> omega

end W9061577.RatioThreeTorsion.OrderBridge
