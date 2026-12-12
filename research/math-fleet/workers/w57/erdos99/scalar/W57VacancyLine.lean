import Mathlib

namespace W57.VacancyLine

/-- Abstract finite row variation. B is the cumulative nonnegative
budget for negative projection increments along a clean occupied line. -/
theorem row_projection_budget (a B : ℕ → ℝ) (N i : ℕ)
    (hi : i ≤ N) (ha0 : a 0 = 0) (haN : a N = 0)
    (hB0 : B 0 = 0) (hB : Monotone B)
    (hstep : ∀ k : ℕ, a k - a (k+1) ≤ B (k+1) - B k) :
    |a i| ≤ B N := by
  have hm (j k : ℕ) : a j + B j ≤ a (j+k) + B (j+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh := hstep (j+k)
      have heq : j + (k+1) = j+k+1 := by omega
      change a j + B j ≤ a (j+(k+1)) + B (j+(k+1))
      rw [heq]
      linarith
  have hlo := hm 0 i
  simp only [Nat.zero_add, ha0, hB0, zero_add] at hlo
  have hhi := hm i (N-i)
  have heq : i + (N-i) = N := by omega
  rw [heq, haN, zero_add] at hhi
  have hb_lo : 0 ≤ B i := by
    have hh := hB (Nat.zero_le i)
    simpa only [hB0] using hh
  have hb_hi := hB hi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If at most one vacancy makes every occupied label good, a
positive maximal displacement cannot satisfy the quadratic bound. -/
theorem ultrathin_two_slots (g bad : ℕ) (L M : ℝ)
    (hM : 0 < M) (hsmall : 4*L*M < 1)
    (hbad : bad ≤ 3*g*(g-1))
    (hmax : bad = 0 → M ≤ 4*L*M^2) :
    2 ≤ g := by
  by_contra! hg
  have hcases : g = 0 ∨ g = 1 := by omega
  have hb : bad = 0 := by
    rcases hcases with h0 | h1
    · rw [h0] at hbad
      simpa using hbad
    · rw [h1] at hbad
      simpa using hbad
  have hp := hmax hb
  have hstrict := mul_lt_mul_of_pos_right hsmall hM
  nlinarith

/-- A majority of the displacement mass is carried by the exceptional
intersections when the uniform displacement is ultrathin. -/
theorem mass_localization (total good bad L M g : ℝ)
    (ht : 0 ≤ total) (hsplit : total = good + bad)
    (hgood : good ≤ 12*L*M*total) (hsmall : 24*L*M ≤ 1)
    (hbad : bad ≤ 3*M*g*(g-1)) :
    total ≤ 6*M*g*(g-1) := by
  have hh := mul_le_mul_of_nonneg_right hsmall ht
  nlinarith

/-- Convert the endpoint displacement error to a squared-length error. -/
theorem near_square_gap (s B : ℝ) (hs : 1 ≤ s)
    (hB : 0 ≤ B) (hnear : s ≤ 1+B) :
    s^2 - 1 ≤ 2*B+B^2 := by
  have hh : 0 ≤ s + (1+B) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hnear) hh]

/-- A rational squared length cannot be nonunit below its reciprocal
denominator gap. -/
theorem rational_gap (p q : ℕ) (B : ℝ) (hq : 0 < q) (hp : q ≤ p)
    (hnear : (p : ℝ)/(q : ℝ)-1 ≤ B)
    (hsmall : (q : ℝ)*B < 1) : p = q := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hh : (p : ℝ)/(q : ℝ) ≤ 1+B := by linarith
  have hmul := (div_le_iff₀ hqr).mp hh
  by_contra hne
  have hp' : q+1 ≤ p := by omega
  have hpr : (q : ℝ)+1 ≤ (p : ℝ) := by exact_mod_cast hp'
  nlinarith

/-- Aggregate two-slot refill budget, after the geometric diameter-cover
argument provides the strict integer inequality. -/
theorem two_slot_cover (components cover gain : ℕ)
    (hgain : 2*components ≤ gain) (hstrict : gain < cover) :
    components ≤ (cover-1)/2 := by omega

end W57.VacancyLine
