import Mathlib

/-! The final factorization in Zhu Huilin's proof of (4x^4-3y^2=1).
The odd-square parameters yield two coprime factors of a square. The first
factor is one less than a square, so it can only vanish. -/

namespace Nagell164

theorem zhu_descent {A B : ℤ} (ha : 0 < A) (hb : 0 < B)
    (hoa : Odd A) (hob : Odd B)
    (eq : 9 * (A ^ 2 - B ^ 2) ^ 2 = 8 * (A ^ 4 - 1)) :
    A = 1 ∧ B = 1 := by
  obtain ⟨a, ha'⟩ := hoa
  obtain ⟨b, hb'⟩ := hob
  let d := a * (a + 1)
  let e := b * (b + 1)
  have cop : IsCoprime (A ^ 2 - 1) (2 * d + 1) := by
    refine ⟨d, 1 - 2 * d, ?_⟩
    rw [ha']
    dsimp [d]
    ring
  have prod : (A ^ 2 - 1) * (2 * d + 1) = (3 * (d - e)) ^ 2 := by
    rw [ha', hb'] at eq
    rw [ha']
    dsimp [d, e]
    ring_nf at eq ⊢
    omega
  have ha₁ : 1 ≤ A := by omega
  have nonneg : 0 ≤ A ^ 2 - 1 := by nlinarith only [ha₁, sq_nonneg (A - 1)]
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  have square : A ^ 2 - 1 = z ^ 2 := by
    rcases Int.isUnit_iff.mp u.isUnit with h | h <;> rw [h] at hu
    · simpa using hu.symm
    · simp only [mul_neg, mul_one] at hu
      nlinarith only [hu, nonneg, sq_nonneg z]
  have factors : (A - z) * (A + z) = 1 := by linear_combination square
  have leftUnit := Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨A + z, factors.symm⟩)
  have rightUnit := Int.isUnit_iff.mp (isUnit_of_dvd_one
    (show A + z ∣ (1 : ℤ) from ⟨A - z, by rw [mul_comm, factors]⟩))
  have one : A = 1 := by
    rcases leftUnit with h | h <;> rcases rightUnit with k | k <;> omega
  refine ⟨one, ?_⟩
  rw [one] at eq
  have zero : (1 - B ^ 2) ^ 2 = 0 := by norm_num at eq; linarith only [eq]
  have hz : 1 - B ^ 2 = 0 := by simpa only [sq_eq_zero_iff] using zero
  have hb₁ : 1 ≤ B := by omega
  nlinarith only [hb₁, hz, sq_nonneg (B - 1)]

end Nagell164
