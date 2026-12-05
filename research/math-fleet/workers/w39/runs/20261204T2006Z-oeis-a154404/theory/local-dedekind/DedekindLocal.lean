import Mathlib

/-! The logarithmic Dedekind Euler factor after subtracting one first-order term
per degree-one prime ideal. Its remainder over all rational primes converges,
uniformly dominated by a single summable sequence for every real s ≥ 1. -/

open scoped NumberField

namespace W39.DedekindLocal

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

abbrev rationalIdeal (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}
abbrev Above (p : Nat.Primes) := (rationalIdeal p).primesOver (𝓞 K)

noncomputable instance aboveFintype (p : Nat.Primes) : Fintype (Above K p) :=
  (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (rationalIdeal p)).fintype

theorem above_card_le (p : Nat.Primes) :
    Fintype.card (Above K p) ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  haveI : (rationalIdeal p).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast p.prop.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp p.prop)
  calc
    Fintype.card (Above K p) = ∑ _Q : Above K p, 1 := by simp
    _ ≤ ∑ Q : Above K p, Q.val.ramificationIdx ℤ * Q.val.inertiaDeg ℤ := by
      apply Finset.sum_le_sum
      intro Q _
      exact Nat.mul_pos (Q.val.ramificationIdx_pos ℤ) (Q.val.inertiaDeg_pos ℤ)
    _ = _ := Ideal.sum_ramification_inertia_eq_finrank (rationalIdeal p) (𝓞 K)

theorem log_remainder_bounds {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1 / 2) :
    0 ≤ -Real.log (1-x)-x ∧ -Real.log (1-x)-x ≤ 2*x^2 := by
  have hd : 0 < 1-x := by linarith
  have hlo := Real.log_le_sub_one_of_pos hd
  have hup := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at hup
  refine ⟨by linarith, ?_⟩
  calc
    -Real.log (1-x)-x ≤ (1-x)⁻¹-1-x := by linarith
    _ = x^2 / (1-x) := by field_simp; ring
    _ ≤ 2*x^2 := (div_le_iff₀ hd).mpr (by
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)])

def remainder (p : Nat.Primes) (s : ℝ) : ℝ :=
  ∑ Q : Above K p, let x := (Q.val.absNorm : ℝ) ^ (-s); -Real.log (1-x) - if Q.val.inertiaDeg ℤ = 1 then x else 0

theorem remainder_bounds (p : Nat.Primes) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ remainder K p s ∧ remainder K p s ≤
      (3 * (Module.finrank ℤ (𝓞 K) : ℝ)) * (1/(p : ℝ))^2 := by
  classical
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have localBound (Q : Above K p) :
      let x := (Q.val.absNorm : ℝ) ^ (-s)
      0 ≤ -Real.log (1-x) - (if Q.val.inertiaDeg ℤ = 1 then x else 0) ∧
      -Real.log (1-x) - (if Q.val.inertiaDeg ℤ = 1 then x else 0) ≤
        3 * (1/(p : ℝ))^2 := by
    let N := Q.val.absNorm
    let x : ℝ := (N : ℝ) ^ (-s)
    have hn (k : ℕ) (hk : k ≤ Q.val.inertiaDeg ℤ) : p.val ^ k ≤ N := by
      change p.val^k ≤ Q.val.absNorm
      rw [← Ideal.pow_inertiaDeg p.val Q.val]
      exact Nat.pow_le_pow_right p.prop.pos hk
    have hpn : (p : ℝ) ≤ N := by
      exact_mod_cast (show p.val ≤ N by simpa using hn 1 (Q.val.inertiaDeg_pos ℤ))
    have hx : 0 ≤ x := Real.rpow_nonneg (by positivity) _
    have hxN : x ≤ 1/(N : ℝ) := by
      change (N : ℝ)^(-s) ≤ _
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hxp : x ≤ 1/(p : ℝ) := hxN.trans (one_div_le_one_div_of_le hp hpn)
    have hxhalf : x ≤ 1/2 := hxp.trans ((div_le_iff₀ hp).mpr (by linarith))
    have hxsq := pow_le_pow_left₀ hx hxp 2
    have hlog := log_remainder_bounds hx hxhalf
    change 0 ≤ -Real.log (1-x) - _ ∧ -Real.log (1-x) - _ ≤ _
    by_cases he : Q.val.inertiaDeg ℤ = 1
    · simp only [if_pos he]
      exact ⟨hlog.1, by nlinarith [hlog.2, sq_nonneg (1/(p : ℝ))]⟩
    · simp only [if_neg he, sub_zero]
      have hf := Q.val.inertiaDeg_pos ℤ
      have hpn2 : (p : ℝ)^2 ≤ N := by exact_mod_cast hn 2 (by omega)
      have hu := hxN.trans (one_div_le_one_div_of_le (sq_pos_of_pos hp) hpn2)
      have heq : 1/(p : ℝ)^2 = (1/(p : ℝ))^2 := by simp [one_div, inv_pow]
      rw [heq] at hu
      exact ⟨by linarith [hlog.1], by nlinarith [hlog.2]⟩
  unfold remainder
  refine ⟨Finset.sum_nonneg (fun Q _ => (localBound Q).1), ?_⟩
  calc
    _ ≤ ∑ _Q : Above K p, 3*(1/(p : ℝ))^2 :=
      Finset.sum_le_sum (fun Q _ => (localBound Q).2)
    _ = (Fintype.card (Above K p) : ℝ) * (3*(1/(p : ℝ))^2) := by simp
    _ ≤ (Module.finrank ℤ (𝓞 K) : ℝ) * (3*(1/(p : ℝ))^2) := by
      gcongr
      exact_mod_cast above_card_le K p
    _ = _ := by ring

theorem summable_remainder {s : ℝ} (hs : 1 ≤ s) :
    Summable fun p : Nat.Primes => remainder K p s := by
  have hs2 := (Nat.Primes.summable_rpow (r := (-2 : ℝ))).mpr (by norm_num)
  have hi : Summable (fun p : Nat.Primes => (1/(p : ℝ))^2) := by
    convert hs2 using 1
    funext p
    rw [Real.rpow_neg (show 0 ≤ (p : ℝ) by positivity), Real.rpow_two]
    simp [one_div]
  exact (hi.mul_left (3*(Module.finrank ℤ (𝓞 K) : ℝ))).of_nonneg_of_le
    (fun p => (remainder_bounds K p hs).1) (fun p => (remainder_bounds K p hs).2)

end

end W39.DedekindLocal

#print axioms W39.DedekindLocal.above_card_le
#print axioms W39.DedekindLocal.log_remainder_bounds
#print axioms W39.DedekindLocal.remainder_bounds
#print axioms W39.DedekindLocal.summable_remainder
