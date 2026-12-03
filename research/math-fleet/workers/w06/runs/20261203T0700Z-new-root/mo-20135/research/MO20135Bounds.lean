import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_20135

/-- A convenient exponential upper bound for binomial coefficients. -/
theorem choose_le_three_mul_div_pow (n s : ℕ) (hs : 0 < s) :
    (n.choose s : ℝ) ≤ (3 * (n : ℝ) / s) ^ s := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hfac : 0 < (s.factorial : ℝ) := by positivity
  have hterm := Real.pow_div_factorial_le_exp (x := (s : ℝ)) (by positivity) s
  have hexp : Real.exp (s : ℝ) ≤ (3 : ℝ) ^ s := by
    rw [show (s : ℝ) = (s : ℝ) * 1 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hsf := (div_le_iff₀ hfac).mp (hterm.trans hexp)
  calc
    (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
    _ ≤ (3 * (n : ℝ) / s) ^ s := by
      rw [div_pow, mul_pow, div_le_div_iff₀ hfac (pow_pos hs' _)]
      calc
        (n : ℝ)^s * (s : ℝ)^s ≤ (n : ℝ)^s * (3^s * (s.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hsf (by positivity)
        _ = _ := by ring

/-- Probability that a uniform `m`-subset of an `N`-set contains a specified `r`-subset. -/
theorem choose_sub_le_ratio_pow {N m r : ℕ} (hm : m ≤ N) (hr : r ≤ m) :
    ((N-r).choose (m-r) : ℝ) ≤ ((m : ℝ) / N)^r * N.choose m := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrm : r < m := by omega
    have hrN : r < N := by omega
    have hnr : 0 < ((N : ℝ) - r) := sub_pos.mpr (by exact_mod_cast hrN)
    have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNn : N - (r + 1) + 1 = N - r := by omega
    have hmn : m - (r + 1) + 1 = m - r := by omega
    have hstep := Nat.add_one_mul_choose_eq (N - (r + 1)) (m - (r + 1))
    rw [hNn, hmn] at hstep
    have hstep' : ((N : ℝ) - r) * ((N-(r+1)).choose (m-(r+1)) : ℝ) =
        ((N-r).choose (m-r) : ℝ) * ((m : ℝ) - r) := by
      rw [← Nat.cast_sub (show r ≤ N by omega), ← Nat.cast_sub (show r ≤ m by omega)]
      exact_mod_cast hstep
    have hratio : ((m : ℝ) - r) / (N - r) ≤ (m : ℝ) / N := by
      rw [div_le_div_iff₀ hnr hN]
      have h₁ : (m : ℝ) ≤ N := by exact_mod_cast hm
      nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (r : ℝ) by positivity)]
    calc
      ((N-(r+1)).choose (m-(r+1)) : ℝ) =
          (((m : ℝ)-r) / (N-r)) * ((N-r).choose (m-r) : ℝ) := by
        field_simp
        linarith
      _ ≤ ((m : ℝ)/N) * (((m : ℝ)/N)^r * (N.choose m : ℝ)) :=
        mul_le_mul hratio (ih (by omega)) (by positivity) (by positivity)
      _ = _ := by ring

/-- A union bound summand for locally sparse fixed-size graphs. -/
theorem choose_bad_set_term_le {n d s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (hm : d * n ≤ n.choose 2) (hr : 2*s ≤ d*n) (hcut : 1024*d^2*s ≤ n) :
    (n.choose s : ℝ) * ((s.choose 2).choose (2*s) : ℝ) *
      (((n.choose 2) - 2*s).choose (d*n - 2*s) : ℝ) ≤
      (1/4 : ℝ)^s * (n.choose 2).choose (d*n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hspos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hNpos : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hcut' : 1024 * (d : ℝ)^2*s ≤ n := by exact_mod_cast hcut
  have hN : (n : ℝ)^2 ≤ 4 * (n.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two ℝ]
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hn')]
  have hinner : ((s.choose 2).choose (2*s) : ℝ) ≤ (s : ℝ)^(2*s) := by
    refine (choose_le_three_mul_div_pow (s.choose 2) (2*s) (by omega)).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (show (0 : ℝ) < 2*s by positivity),
      Nat.cast_choose_two ℝ]
    nlinarith [sq_nonneg (s : ℝ)]
  have hratio : ((d*n : ℕ) : ℝ) / (n.choose 2 : ℝ) ≤ 4*(d : ℝ)/n := by
    rw [Nat.cast_mul, div_le_div_iff₀ hNpos hnpos]
    nlinarith [mul_le_mul_of_nonneg_left hN (show 0 ≤ (d : ℝ) by positivity)]
  have hratioPow := pow_le_pow_left₀ (by positivity) hratio (2*s)
  have hnum : (3*(n : ℝ)/s) * (s : ℝ)^2 * (4*(d : ℝ)/n)^2 ≤ 1/4 := by
    calc
      _ = (48*(d : ℝ)^2*s)/n := by field_simp; ring
      _ ≤ 1/4 := by
        rw [div_le_iff₀ hnpos]
        nlinarith [mul_nonneg (sq_nonneg (d : ℝ)) hspos.le]
  have hcount := choose_sub_le_ratio_pow hm hr
  calc
    _ ≤ ((3*(n : ℝ)/s)^s * (s : ℝ)^(2*s)) *
        (((4*(d : ℝ)/n)^(2*s)) * ((n.choose 2).choose (d*n) : ℝ)) := by
      exact mul_le_mul
        (mul_le_mul (choose_le_three_mul_div_pow n s hs) hinner (by positivity) (by positivity))
        (hcount.trans (mul_le_mul_of_nonneg_right hratioPow (by positivity)))
        (by positivity) (by positivity)
    _ = ((3*(n : ℝ)/s) * (s : ℝ)^2 * (4*(d : ℝ)/n)^2)^s *
        ((n.choose 2).choose (d*n) : ℝ) := by
      rw [mul_pow, mul_pow, pow_mul, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hnum s) (by positivity)

end OMA.S_mo_20135
