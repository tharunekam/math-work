import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.OddDescent
import Mathlib

/-! Binary polynomial gcd test for odd-relative-degree derivative descent.
All polynomials in the computable test have coefficients in the two-element field.
Canonical oeis-a401119 is attributed to @max-otc. -/

namespace MathFleet.W23.A401119

open Polynomial

noncomputable def binaryFieldPolynomial (n : ℕ) : (ZMod 2)[X] := X ^ (2 ^ n) - X

noncomputable def binaryDerivativePolynomial (d : ℕ) : (ZMod 2)[X] := (X + 1) ^ d + X ^ d

noncomputable def binaryDerivativeFixedPolynomial (e d : ℕ) : (ZMod 2)[X] :=
  (binaryDerivativePolynomial d) ^ (2 ^ e) - binaryDerivativePolynomial d

theorem full_field_polynomial_dvd_of_vanishing {K : Type*} [Field K] [Fintype K]
    (p : K[X]) (hv : ∀ x : K, p.eval x = 0) : (X ^ (Fintype.card K) - X) ∣ p := by
  classical
  by_cases hp : p = 0
  · rw [hp]
    exact dvd_zero _
  have hs : (X ^ (Fintype.card K) - X : K[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      ← Finset.card_def, Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
  apply hs.dvd_of_roots_le_roots (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card)
  rw [FiniteField.roots_X_pow_card_sub_X]
  apply (Multiset.le_iff_subset (Finset.univ : Finset K).nodup).mpr
  intro x _
  exact (mem_roots hp).mpr (hv x)

theorem binary_field_gcd_dvd_iff {n : ℕ} (hn : n ≠ 0) (B E : (ZMod 2)[X]) :
    EuclideanDomain.gcd (binaryFieldPolynomial n) B ∣ E ↔
      ∀ x : GaloisField 2 n, B.eval₂ (algebraMap (ZMod 2) (GaloisField 2 n)) x = 0 →
        E.eval₂ (algebraMap (ZMod 2) (GaloisField 2 n)) x = 0 := by
  classical
  let K := GaloisField 2 n
  let : Fintype K := Fintype.ofFinite _
  let ι := algebraMap (ZMod 2) K
  let A := binaryFieldPolynomial n
  let M := 2 ^ n - 1
  have hc : Fintype.card K = 2 ^ n := by
    simpa only [K, Nat.card_eq_fintype_card] using GaloisField.card 2 n hn
  have hA : A.map ι = (X ^ (Fintype.card K) - X : K[X]) := by
    simp [A, binaryFieldPolynomial, hc]
  constructor
  · rintro ⟨T, hT⟩ x hx
    let ev := eval₂RingHom ι x
    have hAx : ev A = 0 := by
      change A.eval₂ ι x = 0
      rw [eval₂_eq_eval_map, hA]
      simp only [eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]
    have hBx : ev B = 0 := hx
    have hg : ev (EuclideanDomain.gcd A B) = 0 := by
      rw [EuclideanDomain.gcd_eq_gcd_ab]
      simp only [map_add, map_mul, hAx, hBx, zero_mul, add_zero]
    change ev E = 0
    rw [hT, map_mul, hg, zero_mul]
  · intro h
    have hvan : A ∣ E * (B ^ M - 1) := by
      apply (map_dvd_map' ι).mp
      rw [hA]
      apply full_field_polynomial_dvd_of_vanishing
      intro x
      let ev := eval₂RingHom ι x
      rw [eval_map]
      change ev (E * (B ^ M - 1)) = 0
      rw [map_mul, map_sub, map_pow, map_one]
      by_cases hBx : ev B = 0
      · exact mul_eq_zero.mpr (Or.inl (h x hBx))
      · have hp : (ev B) ^ M = 1 := by
          simpa only [M, hc] using FiniteField.pow_card_sub_one_eq_one (ev B) hBx
        rw [hp, sub_self, mul_zero]
    have hpos : M ≠ 0 := by
      have hq := Nat.one_lt_pow hn (by decide : 1 < (2 : ℕ))
      dsimp [M]
      omega
    have h1 : EuclideanDomain.gcd A B ∣ E * (B ^ M - 1) :=
      (EuclideanDomain.gcd_dvd_left A B).trans hvan
    have h2 : EuclideanDomain.gcd A B ∣ E * B ^ M :=
      dvd_mul_of_dvd_right ((EuclideanDomain.gcd_dvd_right A B).trans
        (dvd_pow_self B hpos)) E
    have h3 := dvd_sub h2 h1
    rwa [show E * B ^ M - E * (B ^ M - 1) = E by ring] at h3

theorem binary_derivative_fixed_gcd_iff {n : ℕ} (hn : n ≠ 0) (e d : ℕ) :
    EuclideanDomain.gcd (binaryFieldPolynomial n) (binaryDerivativeFixedPolynomial e d)
      ∣ binaryFieldPolynomial e ↔
      ∀ x : GaloisField 2 n, ((x + 1) ^ d + x ^ d) ^ (2 ^ e) = (x + 1) ^ d + x ^ d →
        x ^ (2 ^ e) = x := by
  rw [binary_field_gcd_dvd_iff hn]
  simp [binaryFieldPolynomial, binaryDerivativeFixedPolynomial, binaryDerivativePolynomial,
    sub_eq_zero]

theorem binary_gcd_dvd_of_diffUnif_le_four {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (hdu : OMA.S_oeis_a401119.diffUnif n d ≤ 4) :
    EuclideanDomain.gcd (binaryFieldPolynomial n) (binaryDerivativeFixedPolynomial e d)
      ∣ binaryFieldPolynomial e := by
  apply (binary_derivative_fixed_gcd_iff hn e d).mpr
  intro x hb
  exact odd_relative_derivative_descent hn hnm hm hdu _ x hb rfl

theorem diffUnif_gt_four_of_binary_factor {n e m d : ℕ} (hn : n ≠ 0)
    (hnm : e * m = n) (hm : Odd m) (f : (ZMod 2)[X])
    (ha : f ∣ binaryFieldPolynomial n) (hb : f ∣ binaryDerivativeFixedPolynomial e d)
    (he : ¬ f ∣ binaryFieldPolynomial e) : 4 < OMA.S_oeis_a401119.diffUnif n d := by
  by_contra h
  exact he ((EuclideanDomain.dvd_gcd ha hb).trans
    (binary_gcd_dvd_of_diffUnif_le_four hn hnm hm (Nat.le_of_not_gt h)))

end MathFleet.W23.A401119
