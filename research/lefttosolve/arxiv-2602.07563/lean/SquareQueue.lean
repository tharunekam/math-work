import Mathlib

namespace WastlundSquareQueue

theorem stepBound {x y a b r : ℂ} {t : ℝ}
    (hx : 3 ≤ ‖x‖) (hy : ‖y‖ ≤ 1)
    (ha : ‖a‖ ≤ t / 2) (hb : ‖b‖ ≤ t) (eqn : x * r = a + y * b) :
    ‖r‖ ≤ t / 2 := by
  have hprod : ‖x‖ * ‖r‖ ≤ ‖a‖ + ‖y‖ * ‖b‖ := by
    rw [← norm_mul, eqn]
    simpa only [norm_mul] using norm_add_le a (y * b)
  have hsmall : ‖y‖ * ‖b‖ ≤ t := by
    calc
      ‖y‖ * ‖b‖ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg b)
      _ ≤ t := by simpa using hb
  have hlarge := mul_le_mul_of_nonneg_right hx (norm_nonneg r)
  linarith

theorem triangleBound (K : ℕ) (q x y : ℕ → ℕ → ℂ)
    (first : ∀ i, q i 0 = 1)
    (outside : ∀ i d, i < d → q i d = 0)
    (row : ∀ i d, i + 1 ≤ K → d + 1 ≤ i + 1 →
      3 ≤ ‖x i d‖ ∧ ‖y i d‖ ≤ 1 ∧
      x i d * q (i + 1) (d + 1) = q i (d + 1) + y i d * q (i + 1) d) :
    ∀ i, i ≤ K → ∀ d, ‖q i d‖ ≤ (1 / 2 : ℝ) ^ d := by
  intro i
  induction i with
  | zero =>
    intro hi d
    cases d with
    | zero => simp [first]
    | succ d =>
      rw [outside 0 (d + 1) (by omega), norm_zero]
      positivity
  | succ i ih =>
    intro hi d
    induction d with
    | zero => simp [first]
    | succ d hd =>
      by_cases hdi : d + 1 ≤ i + 1
      · obtain ⟨hx, hy, he⟩ := row i d hi hdi
        have hp := ih (by omega : i ≤ K) (d + 1)
        have ha : ‖q i (d + 1)‖ ≤ (1 / 2 : ℝ) ^ d / 2 := by
          calc
            ‖q i (d + 1)‖ ≤ (1 / 2 : ℝ) ^ (d + 1) := hp
            _ = (1 / 2 : ℝ) ^ d / 2 := by rw [pow_succ]; ring
        calc
          ‖q (i + 1) (d + 1)‖ ≤ (1 / 2 : ℝ) ^ d / 2 := stepBound hx hy ha hd he
          _ = (1 / 2 : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
      · rw [outside (i + 1) (d + 1) (by omega), norm_zero]
        positivity

def tailSum (q : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => tailSum q n + q (n + 1)

theorem tailBound (q : ℕ → ℂ) (hq : ∀ d, ‖q d‖ ≤ (1 / 2 : ℝ) ^ d) (n : ℕ) :
    ‖tailSum q n‖ ≤ 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [tailSum]
  | succ n ih =>
    calc
      ‖tailSum q (n + 1)‖ ≤ ‖tailSum q n‖ + ‖q (n + 1)‖ :=
        norm_add_le _ _
      _ ≤ (1 - (1 / 2 : ℝ) ^ n) + (1 / 2 : ℝ) ^ (n + 1) :=
        add_le_add ih (hq (n + 1))
      _ = 1 - (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

theorem terminalNonzero (K : ℕ) (q x y : ℕ → ℕ → ℂ)
    (first : ∀ i, q i 0 = 1)
    (outside : ∀ i d, i < d → q i d = 0)
    (row : ∀ i d, i + 1 ≤ K → d + 1 ≤ i + 1 →
      3 ≤ ‖x i d‖ ∧ ‖y i d‖ ≤ 1 ∧
      x i d * q (i + 1) (d + 1) = q i (d + 1) + y i d * q (i + 1) d) :
    (1 : ℂ) + tailSum (q K) K ≠ 0 := by
  have hb := tailBound (q K) (triangleBound K q x y first outside row K (le_refl K)) K
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
  intro hz
  have hneg : tailSum (q K) K = -(1 : ℂ) := by linear_combination hz
  rw [hneg, norm_neg, norm_one] at hb
  linarith

end WastlundSquareQueue
