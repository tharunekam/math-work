import W34GroupFourier

/-!
# Vanishing under unit powers of finite characters

A rational polynomial vanishing at a primitive root vanishes at every coprime
power, since the minimal polynomial remains the same cyclotomic polynomial.
Expressing character values as powers of a primitive root transfers this fact
to indicator sums, including doubling in odd-order groups.
-/

open scoped BigOperators
open Polynomial

namespace W34CyclotomicModes

open W34GroupFourier

noncomputable def codePolynomial {ι : Type*} (S : Finset ι) (k : ι → ℕ) : ℚ[X] :=
  ∑ i ∈ S, X^(k i)

theorem aeval_codePolynomial {ι : Type*} (S : Finset ι) (k : ι → ℕ) (z : ℂ) :
    aeval z (codePolynomial S k) = ∑ i ∈ S, z^(k i) := by
  simp [codePolynomial]

theorem sum_powers_zero_iff {ι : Type*} (S : Finset ι) (k : ι → ℕ)
    {n r : ℕ} {z : ℂ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hr : r.Coprime n) :
    (∑ i ∈ S, z^(k i)) = 0 ↔ (∑ i ∈ S, (z^r)^(k i)) = 0 := by
  have he : minpoly ℚ z = minpoly ℚ (z^r) :=
    (Polynomial.cyclotomic_eq_minpoly_rat hz hn).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat (hz.pow_of_coprime r hr) hn)
  calc
    _ ↔ aeval z (codePolynomial S k) = 0 := by rw [aeval_codePolynomial]
    _ ↔ minpoly ℚ z ∣ codePolynomial S k := minpoly.dvd_iff.symm
    _ ↔ minpoly ℚ (z^r) ∣ codePolynomial S k := by rw [he]
    _ ↔ aeval (z^r) (codePolynomial S k) = 0 := minpoly.dvd_iff
    _ ↔ _ := by rw [aeval_codePolynomial]

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem amplitude_nsmul_zero_iff (A : Finset G) (χ : AddChar G ℂ)
    (r : ℕ) (hr : r.Coprime (Fintype.card G)) :
    amplitude A χ = 0 ↔ amplitude A (r • χ) = 0 := by
  classical
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (Fintype.card G) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ Fintype.card_ne_zero⟩
  have hv (a : G) : (χ a)^(Fintype.card G) = 1 := by
    rw [← χ.map_nsmul_eq_pow, card_nsmul_eq_zero, χ.map_zero_eq_one]
  let k (a : G) : ℕ := Classical.choose (hz.eq_pow_of_pow_eq_one (hv a))
  have hk (a : G) : z^(k a) = χ a :=
    (Classical.choose_spec (hz.eq_pow_of_pow_eq_one (hv a))).2
  have hk' (a : G) : (z^r)^(k a) = (r • χ) a := by
    rw [AddChar.nsmul_apply, ← hk a, ← pow_mul, ← pow_mul, Nat.mul_comm]
  calc
    _ ↔ (∑ a ∈ A, z^(k a)) = 0 := by simp only [amplitude, hk]
    _ ↔ (∑ a ∈ A, (z^r)^(k a)) = 0 :=
      sum_powers_zero_iff A k Fintype.card_pos hz hr
    _ ↔ _ := by simp only [amplitude, hk']

theorem nsmul_ne_zero_of_coprime (χ : AddChar G ℂ) (r : ℕ)
    (hr : r.Coprime (Fintype.card G)) (hχ : χ ≠ 0) : r • χ ≠ 0 := by
  apply AddChar.sum_eq_zero_iff_ne_zero.mp
  exact (amplitude_nsmul_zero_iff Finset.univ χ r hr).mp
    (AddChar.sum_eq_zero_iff_ne_zero.mpr hχ)

theorem double_amplitude_nonzero (A : Finset G) (χ : AddChar G ℂ)
    (hodd : Nat.Coprime 2 (Fintype.card G)) (hχ : amplitude A χ ≠ 0) :
    amplitude A (χ+χ) ≠ 0 := by
  simpa only [two_nsmul] using
    fun h => hχ ((amplitude_nsmul_zero_iff A χ 2 hodd).mpr h)

end W34CyclotomicModes
