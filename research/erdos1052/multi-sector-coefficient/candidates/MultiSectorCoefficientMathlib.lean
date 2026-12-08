import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MultiSectorCoefficientMathlib

open Polynomial
open scoped BigOperators ArithmeticFunction.Moebius

theorem eval_prime_new {R : Type*} [CommRing R] (q : R) {n p : ℕ}
    (hp : p.Prime) (hn : ¬ p ∣ n) :
    (cyclotomic n R).eval (q ^ p) =
      (cyclotomic (n * p) R).eval q * (cyclotomic n R).eval q := by
  simpa only [expand_eval, eval_mul] using
    congrArg (eval q) (cyclotomic_expand_eq_cyclotomic_mul hp hn R)

theorem eval_prime_repeated {R : Type*} [CommRing R] (q : R) {n p : ℕ}
    (hp : p.Prime) (hn : p ∣ n) :
    (cyclotomic n R).eval (q ^ p) = (cyclotomic (n * p) R).eval q := by
  simpa only [expand_eval] using
    congrArg (eval q) (cyclotomic_expand_eq_cyclotomic hp hn R)

private theorem divisor_eval (q : ℚ) {n : ℕ} (hn : 0 < n) :
    (∏ d ∈ n.divisors, (cyclotomic d ℚ).eval q) = q ^ n - 1 := by
  simpa only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] using
    congrArg (eval q) (prod_cyclotomic_eq_X_pow_sub_one hn ℚ)

/-- Product of the actual even-index cyclotomic values over divisors of an odd index. -/
theorem odd_divisor_product {q : ℚ} (hq : 1 < q) {n : ℕ} (hn : 0 < n)
    (hodd : ¬ 2 ∣ n) :
    (∏ d ∈ n.divisors, (cyclotomic (d * 2) ℚ).eval q) = q ^ n + 1 := by
  have hpow : 1 < q ^ n := one_lt_pow₀ hq hn.ne'
  apply mul_right_cancel₀ (sub_ne_zero.mpr hpow.ne')
  calc
    (∏ d ∈ n.divisors, (cyclotomic (d * 2) ℚ).eval q) * (q ^ n - 1) =
        ∏ d ∈ n.divisors, (cyclotomic (d * 2) ℚ).eval q * (cyclotomic d ℚ).eval q := by
      rw [← divisor_eval q hn, Finset.prod_mul_distrib]
    _ = ∏ d ∈ n.divisors, (cyclotomic d ℚ).eval (q ^ 2) := by
      apply Finset.prod_congr rfl
      intro d hd
      exact (eval_prime_new q Nat.prime_two
        (fun h => hodd (h.trans (Nat.dvd_of_mem_divisors hd)))).symm
    _ = (q ^ 2) ^ n - 1 := divisor_eval (q ^ 2) hn
    _ = (q ^ n + 1) * (q ^ n - 1) := by
      rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
      ring

/-- The normalized cyclotomic value is a product of distinct positive
degree factors raised to their arithmetic Möbius exponents. -/
theorem odd_normalized_moebius {q : ℚ} (hq : 1 < q) {j : ℕ} (hj : Odd j) :
    (cyclotomic (2 * j) ℚ).eval q / q ^ (2 * j).totient =
      ∏ x ∈ j.divisorsAntidiagonal, (1 + (q ^ x.2)⁻¹) ^ μ x.1 := by
  let f : ℕ → ℚ := fun t => (cyclotomic (t * 2) ℚ).eval q / q ^ t.totient
  let g : ℕ → ℚ := fun t => 1 + (q ^ t)⁻¹
  have qpos : 0 < q := lt_trans zero_lt_one hq
  have hf : ∀ t > 0, f t ≠ 0 := fun t _ =>
    div_ne_zero (cyclotomic_pos' (t * 2) hq).ne' (pow_ne_zero _ qpos.ne')
  have hg : ∀ t > 0, g t ≠ 0 := fun t _ =>
    (add_pos zero_lt_one (inv_pos.mpr (pow_pos qpos t))).ne'
  have hOdd : ¬ 2 ∣ j := by
    obtain ⟨k, hk⟩ := hj
    rintro ⟨l, hl⟩
    omega
  have hjpos : 0 < j := Nat.pos_of_ne_zero (by
    intro e
    apply hOdd
    rw [e]
    exact dvd_zero 2)
  have inversion := (ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero
    {t : ℕ | ¬ 2 ∣ t} (fun _ _ hd h htwo => h (htwo.trans hd)) hf hg).mp
  have divisor_id : ∀ n > 0, n ∈ {t : ℕ | ¬ 2 ∣ t} →
      (∏ d ∈ n.divisors, f d) = g n := by
    intro n hn h
    dsimp only [f, g]
    rw [Finset.prod_div_distrib, odd_divisor_product hq hn h,
      Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    have hnz : q ^ n ≠ 0 := pow_ne_zero _ qpos.ne'
    field_simp <;> ring
  have E := (inversion divisor_id j hjpos hOdd).symm
  rw [Nat.totient_two_mul_of_odd hj, Nat.mul_comm 2 j]
  exact E

end MultiSectorCoefficientMathlib

