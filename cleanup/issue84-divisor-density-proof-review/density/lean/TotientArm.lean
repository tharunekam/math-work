import Separation
import TotientDensityTarget

/-! Multiplying by a prime changes the totient ratio by exactly its old value divided by that prime. -/

namespace A382837Density

open A071324 A071324.PrimeShell

noncomputable def totientRatio (n : ℕ) : ℝ := (n.totient : ℝ) / (n : ℝ)

noncomputable def deficit (n : ℕ) : ℝ := 1 - normalizedValue n - totientRatio n

theorem member_iff_deficit_pos {n : ℕ} (hn : 0 < n) : member n ↔ 0 < deficit n := by
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : deficit n = ((n : ℝ) - (chi n : ℝ) - (n.totient : ℝ)) / n := by
    unfold deficit normalizedValue totientRatio
    field_simp [hr.ne'] <;> ring
  rw [he, lt_div_iff₀ hr, zero_mul, sub_pos]
  unfold member
  constructor <;> intro h <;> exact_mod_cast h

theorem totientRatio_nonneg (s : ℕ) : 0 ≤ totientRatio s := by
  unfold totientRatio
  positivity

theorem totientRatio_mul_prime {s p : ℕ} (hs : 0 < s) (hp : p.Prime) (hsp : s < p) :
    totientRatio (s*p) = totientRatio s - totientRatio s / (p : ℝ) := by
  have hc : s.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hsp) (Nat.le_of_dvd hs h))).symm
  have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold totientRatio
  rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp [hsr, hpr] <;> ring

/-- This bound handles both possible signs of the change in the alternating divisor sum. -/
theorem deficit_mul_prime_gap {s p : ℕ} (hs : 0 < s) (hp : p.Prime) (hsp : s < p) :
    (normalizedValue s - totientRatio s) / (p : ℝ) ≤ |deficit (s*p) - deficit s| := by
  have hd : (normalizedValue (s*p) - normalizedValue s) =
      -(deficit (s*p) - deficit s) + totientRatio s / (p : ℝ) := by
    unfold deficit
    rw [totientRatio_mul_prime hs hp hsp]
    ring
  have hh := abs_add_le (-(deficit (s*p) - deficit s)) (totientRatio s / (p : ℝ))
  rw [← hd, abs_neg, abs_of_nonneg (div_nonneg (totientRatio_nonneg s) (Nat.cast_nonneg _))] at hh
  change |(chi (s*p) : ℝ) / ((s*p : ℕ) : ℝ) - (chi s : ℝ) / (s : ℝ)| ≤ _ at hh
  rw [prime_mul_separation hs hp hsp] at hh
  rw [sub_div]
  change (chi s : ℝ) / (s : ℝ) / (p : ℝ) - totientRatio s / (p : ℝ) ≤ _
  linarith

end A382837Density
