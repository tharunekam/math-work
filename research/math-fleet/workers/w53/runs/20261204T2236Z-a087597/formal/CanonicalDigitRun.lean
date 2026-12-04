import OMAStatements.S_oeis_a087597

namespace A087597.DigitRun

open OMA.S_oeis_a087597

def jump (a b : ℕ) : ℕ := Int.natAbs ((a : ℤ) - b)

/-- Append one low decimal digit to a positive prefix. -/
theorem append_digit {n d : ℕ} (hn : 0 < n) (hd : d < 10) :
    a040115 (d + 10 * n) = jump d (n % 10) + 10 * a040115 n := by
  unfold a040115
  rw [Nat.digits_add 10 (by decide) d n hd (Or.inr (by omega))]
  rw [Nat.digits_of_two_le_of_pos (n := n) (by decide : 2 ≤ 10) hn] <;> rfl

def appendRun (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => d + 10 * appendRun n d k

theorem appendRun_pos {n : ℕ} (d k : ℕ) (hn : 0 < n) :
    0 < appendRun n d k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    change 0 < d + 10 * appendRun n d k
    omega

theorem appendRun_mod (n d k : ℕ) (hd : d < 10) :
    appendRun n d (k+1) % 10 = d := by
  change (d + 10 * appendRun n d k) % 10 = d
  omega

/-- The first appended digit gives the boundary difference. Each further copy
    appends exactly one zero to the decimal difference. -/
theorem appendRun_shift {n d : ℕ} (k : ℕ) (hn : 0 < n) (hd : d < 10) :
    a040115 (appendRun n d (k+1)) =
      10^k * (jump d (n % 10) + 10 * a040115 n) := by
  induction k with
  | zero => simpa only [appendRun, pow_zero, one_mul] using append_digit hn hd
  | succ k ih =>
    change a040115 (d + 10 * appendRun n d (k+1)) = _
    rw [append_digit (appendRun_pos d (k+1) hn) hd,
        appendRun_mod n d k hd, show jump d d = 0 by simp [jump], zero_add, ih, pow_succ]
    <;> ring

/-- Exact natural witness for the canonical triangular predicate. -/
theorem triangular_of_centered_square {m a : ℕ} (h : 8*m+1 = (2*a+1)^2) :
    IsTriangular m := by
  refine ⟨a, ?_⟩
  have he : 2*m = a*(a+1) := by nlinarith
  omega

/-- Arbitrarily large witnesses to both discriminants suffice for the root. -/
theorem infinite_of_centered_squares (m i j : ℕ → ℕ)
    (grow : ∀ B, ∃ t, B < m t)
    (input : ∀ t, 8*m t+1 = (2*i t+1)^2)
    (output : ∀ t, 8*a040115 (m t)+1 = (2*j t+1)^2) :
    a087597Set.Infinite := by
  intro hs
  obtain ⟨B, hB⟩ := hs.bddAbove
  obtain ⟨t, ht⟩ := grow B
  have mem : m t ∈ a087597Set :=
    ⟨triangular_of_centered_square (input t), triangular_of_centered_square (output t)⟩
  exact (not_lt_of_ge (hB mem)) ht

/-- Integral Mordell reconstruction underlying the fixed-output obstruction. -/
theorem mordell_rescale (y a z c : ℤ) (hy : y^2 = a*z^3+c) :
    (a*y)^2 = (a*z)^3 + a^2*c := by
  linear_combination a^2 * hy

end A087597.DigitRun

#print axioms A087597.DigitRun.append_digit
#print axioms A087597.DigitRun.appendRun_shift
#print axioms A087597.DigitRun.triangular_of_centered_square
#print axioms A087597.DigitRun.infinite_of_centered_squares
#print axioms A087597.DigitRun.mordell_rescale
