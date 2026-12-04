import Mathlib


namespace MathFleet.W28

private theorem step_factor_not_dvd {n p : ℕ} (hn : 0 < n) (hp : p = 3 * n + 2) :
    ¬ p ∣ n := by
  intro h
  have hle := Nat.le_of_dvd hn h
  omega

/-- An actual defect-one solution carrying the square-power prime has a unique
    defect-one parent. Conversely every such parent and prime give that child. -/
theorem defect_one_square_descent_iff (m p : ℕ) (hp : p.Prime) :
    (4 * Nat.totient m = 3 * m + 1 ∧ p ∣ m ∧ 3 * m + 1 = (p - 1) ^ 2) ↔
    ∃! n : ℕ, 4 * Nat.totient n = 3 * n + 1 ∧ p = 3 * n + 2 ∧ m = n * p := by
  constructor
  · rintro ⟨hphi, hdiv, hsq⟩
    obtain ⟨n, hn⟩ := hdiv
    have hpstep : p = 3 * n + 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      have hpge := hp.two_le
      obtain ⟨t, ht⟩ : ∃ t : ℕ, p = t + 2 := ⟨p - 2, by omega⟩
      rw [hn, ht, show t + 2 - 1 = t + 1 by omega] at hsq
      rw [ht]
      nlinarith only [hsq]
    have hnpos : 0 < n := by
      by_contra hz
      have hnz : n = 0 := by omega
      simp [hn, hnz] at hphi
    have hnot := step_factor_not_dvd hnpos hpstep
    have hcancel : 4 * Nat.totient n = p - 1 := by
      apply Nat.eq_of_mul_eq_mul_left (n := p - 1) (by omega)
      calc
        (p - 1) * (4 * Nat.totient n) = 4 * Nat.totient m := by
          rw [hn, Nat.totient_mul_of_prime_of_not_dvd hp hnot]
          ring
        _ = (p - 1) ^ 2 := hphi.trans hsq
        _ = (p - 1) * (p - 1) := by ring
    refine ⟨n, ⟨by omega, hpstep, hn.trans (Nat.mul_comm p n)⟩, ?_⟩
    rintro n' ⟨_, hp', _⟩
    omega
  · rintro ⟨n, ⟨hparent, hpstep, hm⟩, _⟩
    have hnpos : 0 < n := by
      by_contra hz
      have hnz : n = 0 := by omega
      simp [hnz] at hparent
    have hnot := step_factor_not_dvd hnpos hpstep
    have hsub : p - 1 = 3 * n + 1 := by omega
    have hsq : 3 * m + 1 = (p - 1) ^ 2 := by
      rw [hm, hsub, hpstep]
      ring
    refine ⟨?_, ⟨n, hm.trans (Nat.mul_comm n p)⟩, hsq⟩
    calc
      4 * Nat.totient m = (p - 1) * (4 * Nat.totient n) := by
        rw [hm, Nat.mul_comm n p, Nat.totient_mul_of_prime_of_not_dvd hp hnot]
        ring
      _ = (p - 1) ^ 2 := by rw [hparent, hsub]; ring
      _ = 3 * m + 1 := hsq.symm

end MathFleet.W28


namespace MathFleet.W28

/-- Squaring a parameter at least four contracts its defect-one weight. -/
theorem squared_parameter_weight_le (X : ℝ) (hX : 4 ≤ X) :
    1 / (Real.log (2 * X ^ 2)) ^ 2 ≤
      (9 / 25 : ℝ) * (1 / (Real.log (2 * X)) ^ 2) := by
  have hpos : 0 < X := by linarith
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hfour : (2 : ℝ) ^ 2 ≤ X := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hX
  have hlogs : 2 * Real.log (2 : ℝ) ≤ Real.log X := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 2) hfour)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hpos.ne'),
    Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne']
  try simp only [Nat.cast_ofNat]
  have hden : 0 < Real.log 2 + Real.log X := by linarith
  have hden' : 0 < Real.log 2 + 2 * Real.log X := by linarith
  calc
    1 / (Real.log 2 + 2 * Real.log X) ^ 2
        ≤ (9 / 25 : ℝ) / (Real.log 2 + Real.log X) ^ 2 := by
          apply (div_le_div_iff₀ (sq_pos_of_pos hden') (sq_pos_of_pos hden)).2
          nlinarith [mul_nonneg (sub_nonneg.mpr hlogs)
            (show 0 ≤ 8 * Real.log 2 + 11 * Real.log X by linarith)]
    _ = _ := by ring

/-- The full real series of weights along iterated squaring is summable. -/
theorem dyadic_chain_weight_bound_sharp (X : ℝ) (hX : 4 ≤ X) :
    Summable (fun j : ℕ => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ∧
      (∑' j : ℕ, 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ≤
        (25 / 16 : ℝ) * (1 / (Real.log (2 * X)) ^ 2) := by
  let f : ℕ → ℝ := fun j => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2
  have hparam (j : ℕ) : 4 ≤ X ^ (2 ^ j : ℕ) := by
    induction j with
    | zero => simpa using hX
    | succ j ih =>
      rw [pow_succ (2 : ℕ) j, pow_mul]
      nlinarith [sq_nonneg (X ^ (2 ^ j : ℕ) - 2)]
  have hstep (j : ℕ) : f (j + 1) ≤ (9 / 25 : ℝ) * f j := by
    dsimp only [f]
    rw [pow_succ (2 : ℕ) j, pow_mul]
    exact squared_parameter_weight_le _ (hparam j)
  have hmajor (j : ℕ) : f j ≤ f 0 * (9 / 25 : ℝ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        f (j + 1) ≤ (9 / 25 : ℝ) * f j := hstep j
        _ ≤ (9 / 25 : ℝ) * (f 0 * (9 / 25 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = f 0 * (9 / 25 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hg : Summable (fun j : ℕ => (9 / 25 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcomparison : Summable (fun j : ℕ => f 0 * (9 / 25 : ℝ) ^ j) :=
    hg.mul_left (f 0)
  have hs : Summable f := Summable.of_nonneg_of_le
    (fun j => by dsimp only [f]; positivity) hmajor hcomparison
  refine ⟨hs, ?_⟩
  calc
    (∑' j : ℕ, f j) ≤ ∑' j : ℕ, f 0 * (9 / 25 : ℝ) ^ j :=
      Summable.tsum_le_tsum hmajor hs hcomparison
    _ = f 0 * (∑' j : ℕ, (9 / 25 : ℝ) ^ j) := hg.tsum_mul_left (f 0)
    _ = (25 / 16 : ℝ) * (1 / (Real.log (2 * X)) ^ 2) := by
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 25) (by norm_num)]
      simp only [f, pow_zero, pow_one]
      ring

/-- In particular the chain obeys the paper's seven-quarters bound. -/
theorem dyadic_chain_weight_bound (X : ℝ) (hX : 4 ≤ X) :
    Summable (fun j : ℕ => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ∧
      (∑' j : ℕ, 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ≤
        (7 / 4 : ℝ) * (1 / (Real.log (2 * X)) ^ 2) := by
  obtain ⟨hs, hb⟩ := dyadic_chain_weight_bound_sharp X hX
  exact ⟨hs, hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩

end MathFleet.W28

namespace MathFleet.W28

/-- The true square-prime descent and the uniform full chain weight bound. -/
theorem square_descent_and_weight :
  (
    ∀ (child factor : ℕ), Nat.Prime factor → (
        (4 * Nat.totient child = 3 * child + 1 ∧ factor ∣ child ∧
          3 * child + 1 = (factor - 1) ^ 2) ↔
        ∃! parent : ℕ, 4 * Nat.totient parent = 3 * parent + 1 ∧
          factor = 3 * parent + 2 ∧ child = parent * factor)
  ) ∧
  (
    ∀ X : ℝ, 4 ≤ X →
        Summable (fun j : ℕ => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ∧
          (∑' j : ℕ, 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ≤
            (25 / 16 : ℝ) * (1 / (Real.log (2 * X)) ^ 2)
  ) :=
  ⟨@defect_one_square_descent_iff, @dyadic_chain_weight_bound_sharp⟩

end MathFleet.W28
