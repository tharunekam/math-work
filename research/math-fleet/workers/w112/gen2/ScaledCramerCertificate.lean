import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Certify physical replacement indices from a scaled left inverse and a
single integrally invertible neighboring square. -/
namespace W112.ScaledCramerCertificate

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem scaled_replacement (B N : Matrix I I ℤ) (d : ℤ)
    (left : N * B = d • (1 : Matrix I I ℤ)) (b : I → ℤ) (j : I) :
    d * (B.updateCol j b).det = B.det * (N.mulVec b) j := by
  have h := congrArg N.mulVec (Matrix.mulVec_cramer B b)
  rw [Matrix.mulVec_mulVec, left, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h
  exact congrFun h j

theorem determinant_of_neighbor (B N : Matrix I I ℤ) (d : ℤ)
    (left : N * B = d • (1 : Matrix I I ℤ)) (b : I → ℤ) (j : I)
    (unit : IsUnit (B.updateCol j b)) (coordinate : (N.mulVec b) j = 1 ∨ (N.mulVec b) j = -1) :
    B.det = d ∨ B.det = -d := by
  have h := scaled_replacement B N d left b j
  have hu := Int.isUnit_eq_one_or ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  rcases hu with hu | hu <;> rcases coordinate with hc | hc <;>
    rw [hu, hc] at h <;> simp only [mul_one, mul_neg_one] at h <;> omega

theorem classification_of_scaled_inverse (B N : Matrix I I ℤ) (d : ℤ) (hd : d ≠ 0)
    (left : N * B = d • (1 : Matrix I I ℤ)) (det : B.det = d ∨ B.det = -d)
    (b : I → ℤ) (checked :
      (∀ i, d ∣ (N.mulVec b) i) ∨ ∃ i, (N.mulVec b) i = 1 ∨ (N.mulVec b) i = -1) :
    (∀ i, d ∣ (B.updateCol i b).det) ∨
      ∃ i, (B.updateCol i b).det = 1 ∨ (B.updateCol i b).det = -1 := by
  have signed (i : I) :
      (B.updateCol i b).det = (N.mulVec b) i ∨
      (B.updateCol i b).det = -((N.mulVec b) i) := by
    have h := scaled_replacement B N d left b i
    rcases det with hp | hm
    · rw [hp] at h
      exact Or.inl (mul_left_cancel₀ hd h)
    · rw [hm, neg_mul, ← mul_neg] at h
      exact Or.inr (mul_left_cancel₀ hd h)
  rcases checked with divisible | ⟨i, unit⟩
  · left
    intro i
    rcases signed i with h | h
    · rw [h]
      exact divisible i
    · rw [h]
      exact dvd_neg.mpr (divisible i)
  · right
    obtain plus | minus := signed i
    · exact ⟨i, by simpa only [plus] using unit⟩
    · exact ⟨i, by omega⟩

end W112.ScaledCramerCertificate
