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

private lemma coordSum_apply (z : GaussianInt) : coordSum z = z.re + z.im := rfl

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
    (j.choose 2).factorization 2 < j / 2 := by
  obtain ⟨k, hk | hk⟩ : ∃ k, j = 2*k ∨ j = 2*k+1 := ⟨j / 2, by omega⟩
  · subst j
    have hk0 : k ≠ 0 := by omega
    have hodd : 2*k-1 ≠ 0 := by omega
    have heq : (2*k).choose 2 = k * (2*k-1) := by
      rw [Nat.choose_two_right]
      calc
        2*k*(2*k-1)/2 = (k*(2*k-1)*2)/2 := by congr 1; ring
        _ = _ := Nat.mul_div_cancel _ (by decide)
    rw [heq, Nat.factorization_mul hk0 hodd, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*k-1), add_zero]
    exact (Nat.factorization_lt 2 hk0).trans_le (by omega)
  · subst j
    have hk0 : k ≠ 0 := by omega
    have heq : (2*k+1).choose 2 = k * (2*k+1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      calc
        (2*k+1)*(2*k)/2 = (k*(2*k+1)*2)/2 := by congr 1; ring
        _ = _ := Nat.mul_div_cancel _ (by decide)
    rw [heq, Nat.factorization_mul hk0 (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*k+1), add_zero]
    exact (Nat.factorization_lt 2 hk0).trans_le (by omega)

private lemma choose_tail_dvd (p j : ℕ) (hj : 2 ≤ j) (hjp : j ≤ p) :
    2 ^ ((p.choose 2).factorization 2 + 1) ∣ p.choose j * 2 ^ (j / 2) := by
  have hc := Nat.choose_ne_zero hjp
  have htwo := Nat.choose_ne_zero (hj.trans hjp)
  have htail : (p-2).choose (j-2) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hjtwo := Nat.choose_ne_zero hj
  have h := congrArg (fun n : ℕ => n.factorization 2) (Nat.choose_mul (n := p) (k := j) (s := 2) hj)
  dsimp only at h
  rw [Nat.factorization_mul hc hjtwo, Nat.factorization_mul htwo htail, Finsupp.add_apply, Finsupp.add_apply] at h
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hc (pow_ne_zero _ (by decide : 2 ≠ 0)))).2
  rw [Nat.factorization_mul hc (pow_ne_zero _ (by decide : 2 ≠ 0)), Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two]
  have := choose_two_order j hj
  omega

private def binTerm (p : ℕ) (s b : ℤ) (j : ℕ) : ℤ :=
  (p.choose j : ℤ) * b ^ j * coordSum (direction s ^ j)

private lemma bin_expand (p : ℕ) (s b : ℤ) :
    coordSum (((b : GaussianInt) * direction s + 1) ^ p) =
      ∑ j ∈ Finset.range (p+1), binTerm p s b j := by
  rw [add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one, mul_pow, ← Int.cast_pow, binTerm]
  rw [mul_comm _ (p.choose j : GaussianInt)]
  change coordSum ((((p.choose j : ℤ) : GaussianInt) *
    (((b^j : ℤ) : GaussianInt) * direction s ^ j))) = _
  rw [coordSum_smul, coordSum_smul]
  ring

private lemma bin_zero (p : ℕ) (s b : ℤ) : binTerm p s b 0 = 1 := by
  simp [binTerm, coordSum_apply]
private lemma bin_one (p : ℕ) (s b : ℤ) : binTerm p s b 1 = p * b * (s + 1) := by
  simp [binTerm, coordSum_apply, direction]
private lemma bin_two_minus (p : ℕ) (b : ℤ) :
    binTerm p (-1) b 2 = -(2 * (p.choose 2 : ℤ) * b ^ 2) := by
  have hv : coordSum (direction (-1) ^ 2) = -2 := by
    norm_num [coordSum_apply, direction, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [binTerm, hv]
  ring

private lemma plus_obstruction (p : ℕ) (hp : Odd p) (b : ℤ) (hb : Even b)
    (hp3 : 3 ≤ p) (h : (∑ j ∈ Finset.range (p+1), binTerm p 1 b j) = 1) : b = 0 := by
  by_contra hb0
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  have dterm (j : ℕ) : 4 * b ∣ binTerm p 1 b (2+j) := by
    have hdir := direction_div 1 (Or.inl rfl) (2+j)
    have hle : 1 ≤ (2+j)/2 := by omega
    have ht : (2 : ℤ) ∣ coordSum (direction 1 ^ (2+j)) :=
      (show (2 : ℤ) ∣ 2 ^ ((2+j)/2) by simpa using pow_dvd_pow (2 : ℤ) hle).trans hdir
    obtain ⟨q, hq⟩ := ht
    refine ⟨(p.choose (2+j) : ℤ) * v * b^j * q, ?_⟩
    rw [binTerm, hq, pow_add b 2 j, hv]
    ring
  have hdvd : 4*b ∣ (∑ j ∈ Finset.range (p-1), binTerm p 1 b (2+j)) :=
    Finset.dvd_sum (fun j _ => dterm j)
  have hsplit := Finset.sum_range_add (binTerm p 1 b) 2 (p-1)
  rw [show 2 + (p-1) = p+1 by omega, h] at hsplit
  have hsmall : (∑ j ∈ Finset.range 2, binTerm p 1 b j) = 1 + (p:ℤ)*b*2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, bin_zero, bin_one]
    norm_num
  rw [hsmall] at hsplit
  obtain ⟨q, hq⟩ := hdvd
  rw [hq] at hsplit
  have hfactor : b * ((p:ℤ) + 2*q) = 0 := by nlinarith only [hsplit]
  have hz := (mul_eq_zero.mp hfactor).resolve_left hb0
  obtain ⟨k,hk⟩ := hp
  omega

private lemma minus_obstruction (p : ℕ) (b : ℤ) (hb : Even b) (hp3 : 3 ≤ p)
    (h : (∑ j ∈ Finset.range (p+1), binTerm p (-1) b j) = 1) : b = 0 := by
  by_contra hb0
  let t := (p.choose 2).factorization 2 + 1
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  have dterm (j : ℕ) (hj : 3+j ≤ p) : (2:ℤ)^t * 2 * b^2 ∣ binTerm p (-1) b (3+j) := by
    have hcoeffNat := choose_tail_dvd p (3+j) (by omega) hj
    have hcoeff : (2:ℤ)^t ∣ (p.choose (3+j) : ℤ) * 2^((3+j)/2) := by
      exact_mod_cast hcoeffNat
    obtain ⟨c,hc⟩ := hcoeff
    obtain ⟨q,hq⟩ := direction_div (-1) (Or.inr rfl) (3+j)
    refine ⟨c * v * b^j * q, ?_⟩
    calc
      binTerm p (-1) b (3+j) =
        ((p.choose (3+j) : ℤ) * 2^((3+j)/2)) * (b^3 * b^j) * q := by
          rw [binTerm, hq, pow_add]; ring
      _ = _ := by rw [hc, hv]; ring
  have hdvd : (2:ℤ)^t * 2 * b^2 ∣ (∑ j ∈ Finset.range (p-2), binTerm p (-1) b (3+j)) := by
    apply Finset.dvd_sum
    intro j hj
    exact dterm j (by have := Finset.mem_range.mp hj; omega)
  have hsplit := Finset.sum_range_add (binTerm p (-1) b) 3 (p-2)
  rw [show 3 + (p-2) = p+1 by omega, h] at hsplit
  have hsmall : (∑ j ∈ Finset.range 3, binTerm p (-1) b j) = 1 - 2*(p.choose 2 : ℤ)*b^2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, bin_zero, bin_one, bin_two_minus]
    ring
  rw [hsmall] at hsplit
  obtain ⟨q, hq⟩ := hdvd
  rw [hq] at hsplit
  have hz : b^2 * ((p.choose 2 : ℤ) - (2:ℤ)^t * q) = 0 := by nlinarith only [hsplit]
  have hh := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb0)
  have hd : (2:ℤ)^t ∣ (p.choose 2 :ℤ) := ⟨q, sub_eq_zero.mp hh⟩
  have hnat : (2:ℕ)^t ∣ p.choose 2 := by exact_mod_cast hd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_ne_zero (by omega : 2 ≤ p))).mp hnat
  change (p.choose 2).factorization 2 + 1 ≤ (p.choose 2).factorization 2 at hle
  omega

theorem binomial_rigidity (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ) (hb : Even b)
    (hd : a + (if p % 4 = 1 then (1 : ℤ) else -1) * b = 1)
    (hF : ((⟨a,b⟩ : GaussianInt)^p).re + ((⟨a,b⟩ : GaussianInt)^p).im = 1) : b = 0 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  change coordSum ((⟨a,b⟩ : GaussianInt)^p) = 1 at hF
  by_cases h4 : p % 4 = 1
  · simp [h4] at hd
    have hroot : (⟨a,b⟩ : GaussianInt) = (b:GaussianInt) * direction (-1) + 1 := by
      ext <;> simp [direction]
      linarith
    rw [hroot, bin_expand] at hF
    exact minus_obstruction p b hb hp3 hF
  · simp [h4] at hd
    have hroot : (⟨a,b⟩ : GaussianInt) = (b:GaussianInt) * direction 1 + 1 := by
      ext <;> simp [direction]
      linarith
    rw [hroot, bin_expand] at hF
    exact plus_obstruction p (hp.odd_of_ne_two hp2) b hb hp3 hF

end Stormer
