prelude
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Dvd
import Init.Data.Nat.Gcd
import Init.Data.Int.Pow
import Init.Omega
import Init.Tactics

/-! General period-divisor argument from Level24ExactOrders, isolated from the level-24 numerical inputs. -/
namespace DyadicPeriodDivisors

private theorem divisor_of_two {n : Nat} (h : n ∣ 2) : n = 1 ∨ n = 2 := by
  have bound : n ≤ 2 := Nat.le_of_dvd (by decide) h
  have nz : n ≠ 0 := by
    intro eq
    subst n
    simp at h
  omega

/-- A divisor missing the full binary factor already divides the preceding power. -/
theorem divisor_two_pow_succ (k x : Nat) (hx : x ∣ 2 ^ (k + 1)) :
    x = 2 ^ (k + 1) ∨ x ∣ 2 ^ k := by
  induction k generalizing x with
  | zero =>
    change x ∣ 2 at hx
    rcases divisor_of_two hx with one | two
    · subst x
      exact Or.inr (Nat.one_dvd _)
    · exact Or.inl two
  | succ k ih =>
    rw [Nat.pow_succ] at hx
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hx
    rcases divisor_of_two hb with one | two
    · subst b
      exact Or.inr (by simpa using ha)
    · subst b
      rcases ih a ha with full | small
      · left
        rw [full, Nat.pow_succ 2 (k + 1)]
      · right
        rw [Nat.pow_succ 2 k]
        exact Nat.mul_dvd_mul_right small 2

/-- If a period and its gcd with the candidate order are periods, testing the
half order and every proper divisor carrying its full binary factor forces the
whole candidate order to divide the period. -/
theorem full_dvd_of_periods {P : Nat → Prop} {k d e : Nat} (hd : 0 < d)
    (multiple : ∀ {a b : Nat}, a ∣ b → P a → P b)
    (gcd_period : P e → P (2 ^ (k + 1) * d) → P (Nat.gcd (2 ^ (k + 1) * d) e))
    (he : P e) (hN : P (2 ^ (k + 1) * d))
    (half : ¬ P (2 ^ k * d))
    (proper : ∀ v : Nat, v ∣ d → v < d → ¬ P (2 ^ (k + 1) * v)) :
    2 ^ (k + 1) * d ∣ e := by
  obtain ⟨u, v, hu, hv, fac⟩ :=
    Nat.dvd_mul.mp (Nat.gcd_dvd_left (2 ^ (k + 1) * d) e)
  have pg := gcd_period he hN
  rw [← fac] at pg
  rcases divisor_two_pow_succ k u hu with full | small
  · subst u
    by_cases eq : v = d
    · subst v
      rw [fac]
      exact Nat.gcd_dvd_right _ _
    · have bound := Nat.le_of_dvd hd hv
      exact (proper v hv (by omega) pg).elim
  · exact (half (multiple (Nat.mul_dvd_mul small hv) pg)).elim

end DyadicPeriodDivisors
