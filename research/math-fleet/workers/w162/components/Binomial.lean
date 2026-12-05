import Mathlib

/-!
# The binomial obstruction in Størmer's odd-exponent equation

After Gaussian factorization and normalization the root is
`1 + b * (s + i)`, where `s = ±1` and `b` is even. In the expansion of
the sum of the coordinates, the first nonconstant nonzero term has strictly
smaller 2-adic valuation than the remaining terms.
-/
namespace Stormer

private def coordSum : GaussianInt →+ ℤ where
  toFun z := z.re + z.im
  map_zero' := rfl
  map_add' a b := by change (a.re + b.re) + (a.im + b.im) = _; ring

private def direction (s : ℤ) : GaussianInt := ⟨s, 1⟩

private lemma coordSum_smul (c : ℤ) (z : GaussianInt) :
    coordSum ((c : GaussianInt) * z) = c * coordSum z := by
  change (((c : GaussianInt) * z).re + ((c : GaussianInt) * z).im) =
    c * (z.re + z.im)
  simp [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring

private lemma direction_div (s : ℤ) (hs : s = 1 ∨ s = -1) (j : ℕ) :
    (2 : ℤ) ^ (j / 2) ∣ coordSum (direction s ^ j) := by
  have h2 : direction s ^ 2 = ((2 : ℤ) : GaussianInt) * (⟨0, s⟩ : GaussianInt) := by
    rcases hs with rfl | rfl <;> ext <;> norm_num [direction, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hpow : direction s ^ j = (((2 : ℤ) ^ (j / 2) : ℤ) : GaussianInt) *
      ((⟨0, s⟩ : GaussianInt) ^ (j / 2) * direction s ^ (j % 2)) := by
    calc
      direction s ^ j = direction s ^ (2 * (j / 2) + j % 2) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_mul, h2, mul_pow, Int.cast_pow]; ring
  rw [hpow, coordSum_smul]
  exact dvd_mul_right _ _

private lemma choose_two_order (j : ℕ) (hj : 2 ≤ j) :
    padicValNat 2 (j.choose 2) < j / 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk | hk⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j / 2, by omega⟩
  · subst j
    have hk0 : k ≠ 0 := by omega
    have hodd : 2*k-1 ≠ 0 := by omega
    have heq : (2*k).choose 2 = k * (2*k-1) := by
      rw [Nat.choose_two_right]
      calc
        2*k*(2*k-1)/2 = (k*(2*k-1)*2)/2 := by congr 1; ring
        _ = _ := Nat.mul_div_cancel _ (by decide)
    rw [heq, padicValNat.mul hk0 hodd, padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*k-1), add_zero]
    exact (padicValNat_le_nat_log k).trans_lt ((Nat.log_lt_self 2 hk0).trans_le (by omega))
  · subst j
    have hk0 : k ≠ 0 := by omega
    have heq : (2*k+1).choose 2 = k * (2*k+1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      calc
        (2*k+1)*(2*k)/2 = (k*(2*k+1)*2)/2 := by congr 1; ring
        _ = _ := Nat.mul_div_cancel _ (by decide)
    rw [heq, padicValNat.mul hk0 (by omega),
      padicValNat.eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*k+1), add_zero]
    exact (padicValNat_le_nat_log k).trans_lt ((Nat.log_lt_self 2 hk0).trans_le (by omega))

private lemma choose_tail_dvd (p j : ℕ) (hj : 2 ≤ j) (hjp : j ≤ p) :
    2 ^ (padicValNat 2 (p.choose 2) + 1) ∣ p.choose j * 2 ^ (j / 2) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := Nat.choose_ne_zero hjp
  have htwo := Nat.choose_ne_zero (hj.trans hjp)
  have htail : (p-2).choose (j-2) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hjtwo := Nat.choose_ne_zero hj
  have h := congrArg (padicValNat 2) (Nat.choose_mul (n := p) (k := j) (s := 2) hj)
  rw [padicValNat.mul hc hjtwo, padicValNat.mul htwo htail] at h
  apply (padicValNat_dvd_iff_le (mul_ne_zero hc (pow_ne_zero _ (by decide : 2 ≠ 0)))).2
  rw [padicValNat.mul hc (pow_ne_zero _ (by decide : 2 ≠ 0)), padicValNat.pow]
  have hself : padicValNat 2 2 = 1 := by decide
  rw [hself, mul_one]
  have := choose_two_order j hj
  omega

end Stormer
