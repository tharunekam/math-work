import CenterFactor

namespace SunA154258.CenterFactor
open A154258.SharedRank

private theorem split_return {p s a : ℕ} (hp : p.Prime)
    (same : Nat.fib (s + 4 * a) ≡ Nat.fib s [MOD p]) :
    p ∣ Nat.fib (2 * a) ∨ p ∣ lucas (s + 2 * a) := by
  rw [even_difference] at same
  apply hp.dvd_mul.mp
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel' (Nat.fib s)
  simpa only [Nat.add_zero] using same

private theorem small_factor {p a : ℕ} (d : p ∣ Nat.fib (2 * a)) : p ∣ Nat.fib (4 * a) :=
  d.trans (Nat.fib_dvd (2 * a) (4 * a) ⟨2, by ring⟩)

private theorem span_factor {p s a b : ℕ} (hab : a ≤ b)
    (la : p ∣ lucas (s + 2 * a)) (lb : p ∣ lucas (s + 2 * b)) :
    p ∣ Nat.fib (4 * (b - a)) := by
  let A := 2 * (s + 2 * a)
  let B := 2 * (s + 2 * b)
  have da : p ∣ Nat.fib A := by
    dsimp [A]
    rw [Nat.fib_two_mul]
    exact dvd_mul_of_dvd_right la _
  have db : p ∣ Nat.fib B := by
    dsimp [B]
    rw [Nat.fib_two_mul]
    exact dvd_mul_of_dvd_right lb _
  have both := Nat.dvd_gcd da db
  rw [← Nat.fib_gcd] at both
  have idiv : Nat.gcd A B ∣ B - A := Nat.dvd_sub (Nat.gcd_dvd_right A B) (Nat.gcd_dvd_left A B)
  have result := both.trans (Nat.fib_dvd _ _ idiv)
  have sub : B - A = 4 * (b - a) := by dsimp [A, B]; omega
  rwa [sub] at result

/-- The only primes dividing three residuals are among the prime divisors of three Fibonacci
numbers indexed just by pairwise separations, independently of the common seed and input. -/
theorem triple_collision_support {p s a b c : ℕ} (hp : p.Prime) (ab : a < b) (bc : b < c)
    (first : Nat.fib (s + 4 * b) ≡ Nat.fib (s + 4 * a) [MOD p])
    (second : Nat.fib (s + 4 * c) ≡ Nat.fib (s + 4 * a) [MOD p]) :
    p ∣ Nat.fib (4 * (b - a)) ∨ p ∣ Nat.fib (4 * (c - a)) ∨ p ∣ Nat.fib (4 * (c - b)) := by
  have fb : Nat.fib (s + 4 * a + 4 * (b - a)) ≡ Nat.fib (s + 4 * a) [MOD p] := by
    simpa only [show s + 4 * a + 4 * (b - a) = s + 4 * b by omega] using first
  have fc : Nat.fib (s + 4 * a + 4 * (c - a)) ≡ Nat.fib (s + 4 * a) [MOD p] := by
    simpa only [show s + 4 * a + 4 * (c - a) = s + 4 * c by omega] using second
  obtain da | la := split_return hp fb
  · exact Or.inl (small_factor da)
  obtain db | lb := split_return hp fc
  · exact Or.inr (Or.inl (small_factor db))
  have result := span_factor (show b - a ≤ c - a by omega) la lb
  rw [show c - a - (b - a) = c - b by omega] at result
  exact Or.inr (Or.inr result)

#print axioms triple_collision_support
end SunA154258.CenterFactor
