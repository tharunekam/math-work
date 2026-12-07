import CenterFactor

namespace SunA154258.CenterFactor
open A154258.SharedRank

private theorem norm_expansion (u : ℕ) :
    (2 * (Nat.fib (u + 1) : ℤ) - (Nat.fib u : ℤ)) ^ 2 - 5 * (Nat.fib u : ℤ) ^ 2 =
      4 * (-1 : ℤ) ^ u := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    have step : (Nat.fib (u + 2) : ℤ) = (Nat.fib u : ℤ) + Nat.fib (u + 1) := by
      exact_mod_cast (@Nat.fib_add_two u)
    change (2 * (Nat.fib (u + 2) : ℤ)-(Nat.fib (u + 1) : ℤ)) ^ 2 -
      5 * (Nat.fib (u + 1) : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ (u + 1)
    rw [step, pow_succ (-1 : ℤ) u]
    linear_combination - ih

theorem lucas_norm (u : ℕ) :
    (lucas u : ℤ) ^ 2 - 5 * (Nat.fib u : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ u := by
  have le : Nat.fib u ≤ 2 * Nat.fib (u + 1) := by
    have step := @Nat.fib_le_fib_succ u
    omega
  simpa only [lucas,Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat] using norm_expansion u

theorem square_of_lucas_divisor {p u : ℕ} [Fact p.Prime] (pLarge : 4 < p)
    (hd : p ∣ lucas u) :
    ∃ w : ZMod p, w ^ 2 = (-1 : ZMod p) ^ (u + 1) * 5 := by
  have norm := congrArg (fun n : ℤ => (n : ZMod p)) (lucas_norm u)
  push_cast at norm
  have hz := (ZMod.natCast_eq_zero_iff (lucas u) p).mpr hd
  rw [hz] at norm
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub] at norm
  have four : (4 : ZMod p) ≠ 0 := by
    intro zero
    have div := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa only [Nat.cast_ofNat] using zero)
    have le := Nat.le_of_dvd (by decide : 0 < 4) div
    omega
  have unitF : (Nat.fib u : ZMod p) ≠ 0 := by
    intro zero
    have impossible : (4 : ZMod p) * (-1) ^ u = 0 := by simpa [zero] using norm.symm
    exact (mul_ne_zero four (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) impossible
  refine ⟨2 / (Nat.fib u : ZMod p),?_⟩
  rcases Nat.even_or_odd u with he | ho
  · simp only [pow_succ (-1 : ZMod p) u, he.neg_one_pow, one_mul]
    rw [he.neg_one_pow,mul_one] at norm
    field_simp [unitF] <;> linear_combination - norm
  · simp only [pow_succ (-1 : ZMod p) u, ho.neg_one_pow, neg_mul_neg, one_mul]
    rw [ho.neg_one_pow,mul_neg_one] at norm
    field_simp [unitF] <;> linear_combination norm

/-- A single quadratic nonresidue test excludes every center return in the allowed height range. -/
theorem quadratic_condition {p s a : ℕ} (hp : p.Prime) (pLarge : 4 < p) (pos : 0 < a)
    (height : Nat.fib (2 * a) < p) (same : Nat.fib (s + 4 * a) ≡ Nat.fib s [MOD p]) :
    ∃ w : ZMod p, w ^ 2 = (-1 : ZMod p) ^ (s + 1) * 5 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,hw⟩ := square_of_lucas_divisor pLarge (lucas_of_return hp pos height same)
  refine ⟨w,?_⟩
  rw [show s + 2 * a + 1 = s + 1 + 2 * a by omega,pow_add,(even_two_mul a).neg_one_pow,mul_one] at hw
  exact hw

#print axioms quadratic_condition
end SunA154258.CenterFactor
