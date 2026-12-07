import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace Erdos470Work.Terminal

open ArithmeticFunction Finset

/-- Geometric sum for the divisor sum of a prime power. -/
def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geometric p k * p + 1

theorem geometric_eq_sigma {p : ℕ} (hp : p.Prime) (k : ℕ) :
    geometric p k = sigma 1 (p^k) := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    have hs : sigma 1 (p^(k+1)) = sigma 1 (p^k) * p + 1 := by
      rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
        Finset.sum_range_succ', pow_zero, Finset.sum_mul]
      simp_rw [pow_succ]
    rw [geometric, ih, hs]

/-- Replacing a prime by a smaller lower bound increases its abundancy cap. -/
theorem cross_ratio {p q : ℕ} (hpq : p ≤ q) (k : ℕ) :
    geometric q k * p^k ≤ geometric p k * q^k := by
  induction k with
  | zero => simp [geometric]
  | succ k ih =>
    calc
      geometric q (k+1) * p^(k+1) =
          (geometric q k * p^k) * (p*q) + p^(k+1) := by
        simp only [geometric,pow_succ]
        ring
      _ ≤ (geometric p k * q^k) * (p*q) + q^(k+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.pow_le_pow_left hpq _)
      _ = geometric p (k+1) * q^(k+1) := by
        simp only [geometric,pow_succ]
        ring

theorem corrected_cross_ratio {p q s e : ℕ} (hpq : p < q) (he : e < s) (k : ℕ) :
    (s*geometric q (k+1)-e)*p^(k+1) <
    (s*geometric p (k+1)-e)*q^(k+1) := by
  have decomp (r : ℕ) : s*geometric r (k+1)-e = (s-e)+s*r*geometric r k := by
    simp only [geometric,Nat.mul_add,Nat.mul_one]
    have hm : s*(geometric r k*r) = s*r*geometric r k := by ring
    omega
  have hpowers : p^(k+1)<q^(k+1) := Nat.pow_lt_pow_left hpq (by omega)
  have hconst := Nat.mul_lt_mul_of_pos_left hpowers (show 0<s-e by omega)
  have hratio := Nat.mul_le_mul_right (s*p*q) (cross_ratio hpq.le k)
  rw [decomp,decomp]
  calc
    ((s-e)+s*q*geometric q k)*p^(k+1) =
        (s-e)*p^(k+1) + (geometric q k*p^k)*(s*p*q) := by
      simp only [pow_succ]
      ring
    _ < (s-e)*q^(k+1) + (geometric p k*q^k)*(s*p*q) :=
      add_lt_add_of_lt_of_le hconst hratio
    _ = ((s-e)+s*p*geometric p k)*q^(k+1) := by
      simp only [pow_succ]
      ring

/-- Once the divisor sum is at most the target, all larger arguments lie strictly below it. -/
theorem strict_after {p q s e c k : ℕ} (hpq : p < q) (he : e < s)
    (h : s*geometric p (k+1) ≤ c*p^(k+1)+e) :
    s*geometric q (k+1) < c*q^(k+1)+e := by
  by_contra hn
  have hlow : c*q^(k+1) ≤ s*geometric q (k+1)-e := by omega
  have hhigh : s*geometric p (k+1)-e ≤ c*p^(k+1) := by omega
  have hrev : (s*geometric p (k+1)-e)*q^(k+1) ≤
      (s*geometric q (k+1)-e)*p^(k+1) := by
    calc
      _ ≤ (c*p^(k+1))*q^(k+1) := Nat.mul_le_mul_right _ hhigh
      _ = (c*q^(k+1))*p^(k+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hlow
  exact (not_lt_of_ge hrev) (corrected_cross_ratio hpq he k)

/-- There is at most one integral root of the last-prime-power equation. -/
theorem root_unique {p q s e c k : ℕ} (he : e < s)
    (h₁ : s*geometric p (k+1) = c*p^(k+1)+e)
    (h₂ : s*geometric q (k+1) = c*q^(k+1)+e) : p=q := by
  rcases lt_trichotomy p q with h | h | h
  · have hbad := strict_after h he h₁.le
    omega
  · exact h
  · have hbad := strict_after h he h₂.le
    omega

/-- Two adjacent strict signs exclude roots at all natural-number arguments. -/
theorem adjacent_excludes {b s e c k : ℕ} (he : e < s)
    (left : c*b^(k+1)+e < s*geometric b (k+1))
    (right : s*geometric (b+1) (k+1) < c*(b+1)^(k+1)+e) (p : ℕ) :
    s*geometric p (k+1) ≠ c*p^(k+1)+e := by
  intro hsol
  by_cases hbelow : p < b
  · have hbad := strict_after hbelow he hsol.le
    omega
  by_cases habove : b+1 < p
  · have hbad := strict_after habove he right.le
    omega
  have hp : p=b ∨ p=b+1 := by omega
  rcases hp with rfl | rfl <;> omega

/-- Bridge a sign certificate to the exact divisor sum of a candidate integer. -/
theorem reject_prime_power {x p e b k : ℕ} (hp : p.Prime) (hc : x.Coprime (p^(k+1)))
    (he : e < sigma 1 x)
    (left : (2*x)*b^(k+1)+e < sigma 1 x*geometric b (k+1))
    (right : sigma 1 x*geometric (b+1) (k+1) < (2*x)*(b+1)^(k+1)+e) :
    sigma 1 (x*p^(k+1)) ≠ 2*(x*p^(k+1))+e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, ← geometric_eq_sigma hp]
  simpa only [Nat.mul_assoc] using adjacent_excludes he left right p

end Erdos470Work.Terminal
