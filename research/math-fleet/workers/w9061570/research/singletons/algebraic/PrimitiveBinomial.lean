/-
The norm calculation is adapted from Mathlib.FieldTheory.KummerPolynomial,
copyright (c) 2023 Andrew Yang and Patrick Lutz, Apache 2.0.
-/
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

open Polynomial AdjoinRoot

namespace Oeis67599.PrimitiveBinomial

/-- We only need an integer-valued functional that carries powers to multiples. -/
theorem irreducible_of_power_weight {K : Type*} [Field K] {n : ℕ} {a : K}
    (w : K → ℤ) (hw : ∀ (x : K) (k : ℕ), w (x ^ k) = (k : ℤ) * w x)
    (hn : 0 < n) (ha : w a = -1) : Irreducible ((X : K[X]) ^ n - C a) := by
  have hnu : ¬ IsUnit ((X : K[X]) ^ n - C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hn, Nat.cast_eq_zero]
    exact hn.ne'
  obtain ⟨g, hg, hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu (X_pow_sub_C_ne_zero hn a)
  have hnorm : (Algebra.norm K (AdjoinRoot.root g)) ^ n = a ^ g.natDegree := by
    have hroot := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd (AdjoinRoot.eval₂_root g)
    rw [eval₂_sub, eval₂_pow, eval₂_C, eval₂_X, sub_eq_zero] at hroot
    rw [← map_pow, hroot, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (powerBasis hg.ne_zero).finrank, powerBasis_dim hg.ne_zero]
  have hscale : (n : ℤ) * w (Algebra.norm K (AdjoinRoot.root g)) =
      -(g.natDegree : ℤ) := by
    simpa only [hw, ha, mul_neg, mul_one] using congrArg (w) hnorm
  have hdiv : (n : ℤ) ∣ (g.natDegree : ℤ) := by
    refine ⟨-w (Algebra.norm K (AdjoinRoot.root g)), ?_⟩
    rw [mul_neg, hscale, neg_neg]
  have hdvd : n ∣ g.natDegree := by exact_mod_cast hdiv
  have hle := Nat.le_of_dvd (natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hg)) hdvd
  refine (associated_of_dvd_of_natDegree_le hd (X_pow_sub_C_ne_zero hn a) ?_).irreducible hg
  simpa only [natDegree_X_pow_sub_C] using hle

/-- A primitive integer combination of rational valuations supplies the weight. -/
theorem irreducible_of_valuation_weights {n : ℕ} {a : ℚ}
    (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) (c : ℕ → ℤ)
    (hn : 0 < n) (ha : s.sum (fun p => c p * padicValRat p a) = -1) :
    Irreducible ((X : ℚ[X]) ^ n - C a) := by
  refine irreducible_of_power_weight (fun x => s.sum fun p => c p * padicValRat p x)
    ?_ hn ha
  intro x k
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hps
  letI : Fact p.Prime := ⟨hp p hps⟩
  rw [padicValRat.pow]
  ring

theorem irreducible_of_val_neg_one {p n : ℕ} [Fact p.Prime] {a : ℚ}
    (hn : 0 < n) (ha : padicValRat p a = -1) :
    Irreducible ((X : ℚ[X]) ^ n - C a) := by
  exact irreducible_of_power_weight (padicValRat p) (fun x _ => padicValRat.pow x) hn ha

/-- The decimal-power multiplier preserves a simple prime distinct from two and five. -/
theorem simple_prime_coefficient {p b : ℕ} [hp : Fact p.Prime] (hb : ¬p ∣ b)
    (h10 : ¬ p ∣ 10) (L : ℕ) :
    padicValRat p ((p : ℚ) * (b : ℚ) * (10 : ℚ)^L) = 1 := by
  have hb' : b ≠ 0 := by intro he; apply hb; rw [he]; exact dvd_zero p
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb'
  have ht : padicValRat p (10 : ℚ) = 0 := by
    change padicValRat p ((10 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h10]
  rw [padicValRat.mul (mul_ne_zero hpq hbq) (pow_ne_zero _ (by norm_num)),
    padicValRat.mul hpq hbq, padicValRat.self hp.out.one_lt, padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd hb, padicValRat.pow, ht]
  simp

/-- This normalized rational binomial is the original numerator divided by its coefficient. -/
theorem normalized_irreducible {p b : ℕ} [Fact p.Prime] (hb : ¬ p ∣ b)
    (h10 : ¬ p ∣ 10) (L n : ℕ) (hn : 0 < n) :
    Irreducible ((X : ℚ[X]) ^ n - C (-((p : ℚ) * (b : ℚ) * 10^L)⁻¹)) := by
  apply irreducible_of_val_neg_one (p := p) hn
  rw [padicValRat.neg, padicValRat.inv, simple_prime_coefficient hb h10 L]

theorem original_scaling (A : ℚ) (hA : A ≠ 0) (n : ℕ) :
    C A * ((X : ℚ[X]) ^ n - C (-A⁻¹)) = C A * X ^ n + 1 := by
  rw [mul_sub, ← map_mul, mul_neg, mul_inv_cancel₀ hA, map_neg, map_one, sub_neg_eq_add]

theorem family_R1 (L n : ℕ) (hn : 0 < n) :
    Irreducible ((X : ℚ[X]) ^ n - C (-((740 : ℚ) * 10^L)⁻¹)) := by
  letI : Fact (Nat.Prime 37) := ⟨by decide⟩
  simpa only [show (37 : ℚ) * 20 = 740 by norm_num] using
    normalized_irreducible (p := 37) (b := 20) (by decide) (by decide) L n hn

theorem family_R2 (L n : ℕ) (hn : 0 < n) :
    Irreducible ((X : ℚ[X]) ^ n - C (-((35730 : ℚ) * 10^L)⁻¹)) := by
  letI : Fact (Nat.Prime 397) := ⟨by decide⟩
  simpa only [show (397 : ℚ) * 90 = 35730 by norm_num] using
    normalized_irreducible (p := 397) (b := 90) (by decide) (by decide) L n hn

theorem family_three_seventh (L n : ℕ) (hn : 0 < n) :
    Irreducible ((X : ℚ[X]) ^ n - C (-((370 : ℚ) * 10^L)⁻¹)) := by
  letI : Fact (Nat.Prime 37) := ⟨by decide⟩
  simpa only [show (37 : ℚ) * 10 = 370 by norm_num] using
    normalized_irreducible (p := 37) (b := 10) (by decide) (by decide) L n hn

end Oeis67599.PrimitiveBinomial
