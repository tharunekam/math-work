import OMAStatements.S_oeis_a087597

/-!
For every positive k, the triangular number at index (40*10^k−1)/3
has k eights, one nine, and k+1 ones. Its canonical difference is
18*10^k, an exact near miss of triangularity at the even exponents.
The append-one-digit proof follows W53's previously verified CanonicalDigitRun.
-/

namespace A087597.W109.OneDigit

open OMA.S_oeis_a087597

def appendRun (p d : ℕ) : ℕ → ℕ
  | 0 => p
  | k+1 => d + 10 * appendRun p d k

private theorem run_succ_left (p d k : ℕ) :
    appendRun p d (k+1) = appendRun (d+10*p) d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change d + 10 * appendRun p d (k+1) = d + 10 * appendRun (d+10*p) d k
    rw [ih]

private theorem run_pos (p d k : ℕ) (hp : 0 < p) : 0 < appendRun p d k := by
  induction k with
  | zero => exact hp
  | succ k ih => change 0 < d + 10 * appendRun p d k; omega

private theorem run_last (p d k : ℕ) (hd : d < 10) (h : p % 10 = d) :
    appendRun p d k % 10 = d := by
  cases k with
  | zero => exact h
  | succ k => change (d + 10 * appendRun p d k) % 10 = d; omega

private theorem append_digit {x a : ℕ} (hx : 0 < x) (ha : a < 10) :
    a040115 (a + 10*x) = Int.natAbs ((a:ℤ) - ↑(x%10)) + 10*a040115 x := by
  unfold a040115
  rw [Nat.digits_add 10 (by decide) a x ha (Or.inr (by omega))]
  rw [Nat.digits_of_two_le_of_pos (n := x) (by decide : 2 ≤ 10) hx] <;> rfl

private theorem run_difference (p d k : ℕ) (hp : 0 < p) (hd : d < 10)
    (h : p % 10 = d) :
    a040115 (appendRun p d k) = 10^k * a040115 p := by
  induction k with
  | zero => simp [appendRun]
  | succ k ih =>
    change a040115 (d + 10*appendRun p d k) = _
    rw [append_digit (run_pos p d k hp) hd, run_last p d k hd h]
    simp only [sub_self, Int.natAbs_zero, zero_add, ih, pow_succ]
    ring

private theorem run_value (p d k : ℕ) :
    9 * appendRun p d k + d = (9*p + d) * 10^k := by
  induction k with
  | zero => simp [appendRun]
  | succ k ih =>
    rw [appendRun, pow_succ]
    linear_combination 10*ih

def index (k : ℕ) : ℕ := (40*10^k-1)/3
def word (k : ℕ) : ℕ := appendRun (1+10*(9+10*appendRun 0 8 k)) 1 k

theorem word_value (k : ℕ) : 9*word k + 1 = 800*(10^k)^2 + 20*10^k := by
  unfold word
  linear_combination run_value (1+10*(9+10*appendRun 0 8 k)) 1 k +
    100 * 10^k * run_value 0 8 k

theorem word_triangular (k : ℕ) : word k = index k * (index k+1) / 2 := by
  let u := appendRun 0 1 k
  have ht : 9*u+1 = 10^k := by simpa [u] using run_value 0 1 k
  have hn : index k = 120*u+13 := by
    unfold index
    rw [← ht]
    omega
  have hw := word_value k
  rw [← ht] at hw
  rw [hn]
  have he : 2*word k = (120*u+13)*(120*u+13+1) := by nlinarith only [hw]
  omega

theorem word_difference {k : ℕ} (hk : 0 < k) : a040115 (word k) = 18*10^k := by
  cases k with
  | zero => omega
  | succ k =>
    let p := appendRun 8 8 k
    have hp : 0 < p := run_pos 8 8 k (by decide)
    have hlast : p % 10 = 8 := run_last 8 8 k (by decide) (by decide)
    have hdiff : a040115 p = 0 := by
      have h := run_difference 8 8 k (by decide) (by decide) (by decide)
      have h8 : a040115 8 = 0 := by decide
      simpa [p, h8] using h
    have h9 : a040115 (9+10*p) = 1 := by
      rw [append_digit hp (by decide), hlast, hdiff] <;> decide
    have h1 : a040115 (1+10*(9+10*p)) = 18 := by
      rw [append_digit (by omega : 0 < 9+10*p) (by decide),
        show (9+10*p)%10 = 9 by omega, h9] <;> decide
    have hr := run_difference (1+10*(9+10*p)) 1 (k+1) (by omega) (by decide) (by omega)
    rw [h1] at hr
    unfold word
    rw [run_succ_left 0 8 k]
    change a040115 (appendRun (1+10*(9+10*p)) 1 (k+1)) = _
    simpa [Nat.mul_comm] using hr

theorem triangular_difference {k : ℕ} (hk : 0 < k) :
    a040115 (index k*(index k+1)/2) = 18*10^k := by
  rw [← word_triangular]
  exact word_difference hk

/-- At every even exponent, changing the digit in position r from 0 to 3
gives the triangular number at index 6*10^r. -/
theorem even_digit_gap {r : ℕ} (hr : 0 < r) :
    (6*10^r)*(6*10^r+1)/2 =
      a040115 (index (2*r)*(index (2*r)+1)/2) + 3*10^r := by
  rw [triangular_difference (by omega : 0 < 2*r)]
  have ht : (10:ℕ)^(2*r) = (10^r)^2 := by rw [Nat.mul_comm 2 r, pow_mul]
  rw [ht]
  have he : (6*10^r)*(6*10^r+1) = 2*(18*(10^r)^2 + 3*10^r) := by ring
  rw [he] <;> omega

end A087597.W109.OneDigit
